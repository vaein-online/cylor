# Sending v3 signatures to a chain that already holds the certificates

```sh
make -C security crypto                      # builds the Lean driver, runs the comparison
python3 security/model/compact_example.py
```

```
  9160 bytes sent: invalid
 28137 bytes sent: valid at (0, 0, 0), rebuilt the detached signature
  9160 bytes sent: valid at (0, 0, 1), rebuilt the detached signature
```

Python signs two documents under the [§9 root](../docs/cylor-xmss-spec.md#9-reproducibility-checks).
The native Lean transport plays the chain. Line one is the first message
record alone: the chain holds no certificate yet and refuses. Line two is
the whole detached signature. The chain accepts it and keeps its two
parent certificates. Line three is the second message record alone. The
chain puts the held certificates in front of it, gets the 28,137 bytes
that Python signed, and verifies them.

The signed inputs, the detached encoding, the [offline verifier](VERIFY.md)
and the published vectors are unchanged. There is no transaction nonce.

## What you write

```lean
import CylorOpenSSL
import Cylor.Compact
open Cylor Cylor.Crypto Cylor.Crypto.V3

def onTransaction (state : Compact.State) (context message payload : Bytes) :
    IO Compact.State := do
  let (verdict, next) ← Compact.step openSSL state context message payload
  match verdict with
  | some accepted => IO.println s!"valid at {accepted.address}"
  | none => IO.println "invalid"
  return next
```

- `Compact.State.init key` is a root before its first signature: the
  pinned key bytes and no certificate.
- `payload` is what the transaction carries. `context` and `message` are
  the exact bytes the chain expects, as for the offline verifier.
- `accepted.address` is the authenticated address. `accepted.signature`
  is the detached signature, rebuilt.
- `next` is the state to store. After `none` it is `state` itself.
- A failed digest call raises an `IO` error. It is never a verdict.

## The rules

All of [Compact.lean](lean/Cylor/Compact.lean) is these five rules.

| | Rule | Code |
|---|---|---|
| State | Per root, the chain keeps the pinned key and the parent certificates of one signature, exactly as sent, root first. The key names the root and, in byte 4, the profile. The first four bytes of each certificate are one digit of the path. | `State`, `State.path` |
| Payload | The detached signature without its profile byte and first `k` certificates. With `k = 0` it is the detached signature itself. | `cut` |
| Length | The payload length alone gives `k`. No byte says it. | `sent`, `omitted` |
| Check | Put the profile byte and the first `k` held certificates in front of the payload. Run the unchanged verifier on these bytes. Refuse when fewer than `k` certificates are held or one has another size. | `rebuild`, `step` |
| Keep | After an acceptance, replace the held certificates by those of the accepted signature only when its slot comes later than the held one, in dictionary order of the digits. Otherwise keep what is held. | `adopt`, `earlier` |

Every check runs all of §5 on the rebuilt bytes. Held certificates are
verified again each time. Nothing is skipped.

The last rule keeps the held path from moving back. Keeping the
certificates of the last accepted signature instead would let one late
transaction from a closed slot replace them. The sender's payloads for
the current slot would then be refused until sent longer.

## Who does what

**The sender** keeps each detached signature. It leaves out the leading
certificates that the chain holds for the root, byte for byte, in the
state the transaction will run on. Matching path digits alone never
decide the cut.

- Leaving out fewer is always safe. A longer cut of the same signature is
  accepted wherever a shorter one is. The whole detached signature is
  accepted in any state.
- A refused payload is sent again as a longer cut of the same signature.
  This needs no signing and no new position.
- The chain holds the certificates of the latest slot among the accepted
  signatures. Send from the first certificate whose bytes differ. For a
  signer reusing its cached certificates, this is where a new slot's
  path leaves the held one. With three levels, the
  first signature of a root travels whole, the first of a new bottom slot
  carries one certificate, and the first under a new root position travels
  whole again.
- A transaction being final does not mean its certificates are still
  held. A later slot replaces them.

**Every node** keeps `State` as chain state and runs `step` on the
root's transactions in the chain's order. The verdict and the next state
are a function of the state, the context, the message and the payload.
A node may cache what it likes, as long as it answers what `step` answers.

**On a reorganisation** a node goes back to the `State` of the fork block
and runs the new branch. Certificates from the dropped branch are gone
with it. A payload that relied on them is refused and sent again longer.

**The signing authority** is not involved. It reserves each position
[irreversibly](SIGNER.md), whatever the chain drops or restores. It never
signs a position again because a chain forgot a transaction.

**A reader without the chain's state** takes the pinned key and the
root's transactions in chain order, each with its context and message.
It runs `replay` from the first transaction, or from a trusted copy of
the `State` at some block. Each accepted step returns the detached
signature. From then on [`V3.verify`](VERIFY.md) alone checks it. The
current state alone is not enough for old transactions: certificates of
closed slots are no longer in it.

## What the chain must guarantee

`step` is safe to call on any stored bytes in one sense: whatever is
held, an acceptance is an acceptance by the offline verifier under the
stored key (`accepted_iff`). Whether a short payload is accepted or
refused still depends on the held certificates. So agreement between
nodes is not in `step`. The chain owes it:

| The chain guarantees | Otherwise |
|---|---|
| The key of each root is authenticated chain state. | Signatures under another key are accepted for the root. |
| The whole `State` is consensus state. Every node holds the same bytes at the same block. | Two honest nodes answer one short payload differently. |
| A root's transactions run in one order on every node. | The same. |
| The verdict, its effect and the next state are stored together or not at all. | The stored certificates no longer match the accepted history. |
| A reorganisation restores the state of the fork block. | A node accepts a payload from certificates of the dropped branch. |
| A stored state comes back only from an authenticated copy. | The node answers short payloads differently from the chain, in either direction. Nothing it accepts fails the offline verifier, but a damaged copy can refuse short payloads for ever (see [below](#where-the-proof-stops)). |
| A failed digest call is no verdict. The node stops and stores nothing. | A node with a failing provider refuses what the others accept. |
| The verification of the rebuilt signature is charged, the reused certificates included, and context and message have a length limit. | Cheap transactions keep validators busy: every cut costs a full verification. |
| An action that must happen once carries an identifier in the signed message, and the context names the chain and the application. Bind the identifier to the first accepted body together with the effect, and restore both on a reorganisation. | The same payment runs twice, with no forgery. |

For the transport, Lean proves that a failed digest call never changes
a verdict or a state. The step returns nothing, or exactly what it
returns without the failure (`step_failing`, `step_failAt`). A replay
from a stored state goes on exactly where the earlier replay stopped
(`replay_append`). Each verdict belongs to the transaction at its own
index (`replay_index`). The comparison adds two observations. One failing
digest call makes the native step an error and leaves the stored state as
it was. A node that kept the certificates of a dropped branch accepts
what a restored node refuses. A node must still stop on a provider
error. Lean cannot keep a caller from catching it and answering
`invalid`. The application below implements the last row of the table.
The chain supplies consensus and atomic storage.

## Applying a signed action at most once

A payment can arrive twice as two cuts of one signature, or as two
signatures from different positions. Give the payment one identifier
and use it in both signatures. For one pinned root, chain and application,
[Actions.Classified](lean/Cylor/ClassifiedActions.lean) distinguishes
an exact retry from a conflicting instruction under the same identifier.
Only the first accepted use takes effect. For frequent restores or a
checkpoint after each insertion, use the [ordered versions of both
rules](#checkpoints-after-every-action).

The signer uses the existing [§3 frame](../docs/cylor-xmss-spec.md) twice.
All four fields are byte strings. The labels are ASCII.

```text
context = F("chain-application", chain, application)
message = F("action", identifier, action_bytes)
```

Start with `Snapshot.init ⟨chain, application⟩ key`. The node
takes the chain and application from that state. It builds the signed
inputs itself from the fixed domain and the two action fields. The
payload uses the ordinary compact cuts.

```lean
import CylorOpenSSL
import Cylor.ClassifiedActions
open Cylor Cylor.Crypto Cylor.Crypto.V3.Actions.Classified

def onAction (s : Snapshot) (identifier body payload : Bytes) : IO Snapshot :=
  advance openSSL s ⟨⟨identifier, body⟩, payload⟩
```

Only a payload that `Compact.step` accepts reaches the lookup. The node
uses the signed identifier as the key and compares the signed body with
the first body accepted under that key, in chain order.

| Prior binding | `receipt.classification` | Binding after acceptance | Effect |
|---|---|---|---|
| None | `.first` | Store the identifier and body | The signed action |
| Same body | `.retry` | Keep the original | None |
| Different body | `.conflict` | Keep the original | None |

For example, for one identifier, accepted bodies A, B, B, A give
`first`, `conflict`, `conflict`, `retry`. A different cut, signature or
signing position alone changes none of these decisions. Every acceptance
uses the exact verdict and next state from `Compact.step`. A conflict can
therefore supply certificates needed to verify the next short payload.
Refusal returns `none` and leaves the snapshot intact. A provider error
propagates without a commit. Stop processing the block on error.

Store the classification, verdict, bindings, transport state and effect
atomically. The example keeps accepted receipts newest first. Only
`s.state` is needed for the next check. Restore the entire snapshot at
the common block on a fork. If it precedes the first use, a different
body can win on the replacement branch. The signing authority keeps
every reservation, including unpublished ones. Chain restoration never
rewinds it.

**Cost and equality.** The [identifier-only rule](lean/Cylor/Actions.lean)
uses a hash set. The classified rule above uses a hash map from identifier
to first body. Both index the full identifier bytes. Each distinct
identifier of length `i` with first body of length `b` retains `i + b`
bytes of content in the map, an extra `b` over the set. This excludes
[container overhead](#cost-of-the-consumed-set) and the separate receipt
log. On a miss the map looks up the key and then inserts it, scanning
the key twice. On a hit it compares one body up to the first mismatch
or the end, at most O(1 + b) additional work. Length and trailing zeros
matter. Neither rule relies on digest uniqueness.

**Proof.** For deterministic hashes, `firstBody` scans the history in
order using just `Compact.step`. The Lean theorem `replay_binding` proves
that lookup after any suffix returns the checkpoint binding if present,
otherwise the first accepted body in that suffix. `replay_classification`
gives the entire commit at any position from the preceding history.
`retry_after` covers a retry after any number of conflicts.

`step_forget` and `replay_forget` project the map to its keys and drop
the classification. For matching checkpoints the two rules give exactly
the same refusals, ordered verdicts, certificates and effects.
`Actions.step_signed` gives offline acceptance and exact decoding of both
frames. `Classified.replay_once` gives the same identifiers in the effects
and bindings with no duplicate effects.

[ActionEquivalence.lean](lean/Cylor/ActionEquivalence.lean) keeps the
original list rule as a specification. `Snapshot.Agrees` requires equal
domain, key, held certificates, path and ordered receipts, plus the same
membership for **every byte string**. Bucket order plays no part.
`step_equiv` proves both rules refuse together or commit matching
snapshots, including the full verdict and optional effect. `replay_equiv`
extends this to every continuation from any matching checkpoints.
`replay_init_equiv` starts at the empty sets.

`replay_once` proves that the identifiers of the effects have no duplicates.
`replay_consistent` proves they account for exactly the indexed identifiers
from any consistent checkpoint. By `replay_append`, replaying the new
branch from the fork snapshot gives the whole result of replaying the
common prefix and that branch together.

For each rule, `advance_eq` identifies the snapshot update with recording
the result of `step`. `step_refused` gives no commit on refusal and
`step_failed` propagates transport failure. By `Actions.replay_throwing`
and `Classified.replay_related` with the [provider relations](lean/Cylor/Failure.lean),
if each digest call returns the specified answer or throws, even a late
error returns no partial snapshot. Commit only a successful result and
keep the previous snapshot on error.

**Comparison.** `make -C security crypto` runs [test_actions.py](model/test_actions.py).
It compares the [native driver](lean/crypto/CheckActions.lean) with an
[independent Python rule](model/actions.py) over `chain.Root` on 87
snapshots each for the hash and ordered sets and maps. All four compare
the key, domain, certificates, consumed keys, addresses, detached
signatures and effects. The classified runs also compare first bodies
and classifications. The test sorts the hash keys and reads the trees
directly in order. The sparse signer signs each position once.

- On profile `0x22`, each cut goes first, then all three repeat. A second
  signature of the same action in the next slot updates the certificates.
  A conflict in a later slot updates them again and a retry now verifies
  with its message record alone. Both shorter cuts of the conflicting
  instruction still give conflicts.
- Restoring the fork undoes both updates. Restoring to before the payment
  also lets either body take effect first on its own branch.
- With 1, 2 and 16 levels, two identifiers authorize the same body.
  At every cut, a change to just the last byte gives a conflict, followed
  by an exact retry from another position. Replays from the key and from
  a checkpoint agree.
- The cases include changed domains, changed field boundaries, empty
  fields, damaged bytes and injected SHA-512 errors on all three paths.
- A history of 32 first uses grows the table twice. Keys include one
  that prefixes another and 30 that agree for 255 bytes and differ only
  in the last byte. Sibling branches from eight keys insert the remaining
  keys in ascending, descending and interleaved order.
  The latest and oldest signatures repeat, then a restore to eight keys
  makes only the discarded keys fresh again. A failing second root hash
  in a two-step replay leaves the first update uncommitted.

**Limits.**

- The set grows by one identifier per effect. Forgetting an identifier
  would let an old valid signature spend it again.

- Assign a distinct identifier to each intended payment and keep it
  stable across retries. Identical bodies under different identifiers
  can represent separate payments.
- The guarantee covers one chain history for this root and domain.
  External effects fall outside it because restoring a block cannot
  undo a transfer made elsewhere.

### Cost of the consumed set

In the identifier-only rule each pinned root, chain and application has
its own `Std.HashSet Bytes`.
After successful verification, `containsThenInsert` hashes the whole
identifier once to select a bucket and compares full keys there. An equal
hash alone can never suppress an effect. A hit leaves the table intact.
A miss adds one entry. Neither the body nor a digest replaces the key.

For a key of length `L`, hashing costs O(L). Comparison examines the common
prefix and then the first mismatch or the end. With `b` entries examined
in the bucket, the cost is O((1 + b) × (1 + L)) including the lookup.
With uniform hashing, the expected number of keys examined stays
constant as the set grows. In the worst case all `n` keys share a bucket, giving
the list's O(n × (1 + L)) bound. Correctness requires no assumption on
the distribution of hashes.

On an unshared table, linking a new entry takes constant work. At about
three quarters full, Lean doubles the bucket array and rehashes the keys.
This costs O(n + total key bytes) for that update and amortizes to constant
work per insertion for bounded lengths. When a saved snapshot shares the
array, the first insertion on a branch copies O(n) bucket pointers even
without a resize. `advance` and `replay` can reuse the array on subsequent
steps if the caller releases the intermediate states. Retaining a snapshot
at every step can incur the copy on every first use.

**Reproduce the comparison** with `make -C security action-index`.
[BenchActions.lean](lean/BenchActions.lean) runs separately from CI.
It times the original list and the identifier-only set, excluding body
classification. The numbers are nanoseconds per operation on an Intel Core Ultra
7 265K host with 64-bit Lean 4.15.0. Each cell is the median of seven
batches divided by 128, rounded down. Each pair gives **list / index**.

| Starting keys | First use | Latest repeat | Oldest repeat | First use from shared index |
|---:|---:|---:|---:|---:|
| 256 | 4,428 / 41 | 149 / 50 | 4,089 / 51 | 516 |
| 4,096 | 56,317 / 38 | 135 / 43 | 57,431 / 52 | 26,749 |
| 65,536 | 916,729 / 101 | 128 / 59 | 1,037,806 / 61 | 663,726 |

The benchmark prebuilds 16-byte keys with a mixed first word so most
comparisons end early. Each batch either inserts 128 distinct fresh keys
without resizing or queries the same previously consumed key 128 times.
The last column starts a separate branch from the same checkpoint for
each insertion and discards it. The driver checks hit counts and sizes.
The timer covers the set operation and loop overhead. Key generation,
setup, signature verification and receipts are outside the loop.
A duplicate still requires [full verification](#what-the-comparison-with-python-covers).

**Storage per identifier.** With `n` keys and `B` buckets the benchmark
counts requested object bytes on this build. A list cell takes 24 bytes.
The index takes 32 bytes per bucket entry, 8 per bucket and 48 for the
table and array headers. Both containers also retain the exact key.
Here, 16 list cells represent 16 bytes of data and take 384 bytes.
At the measured starting sizes `B = 2n`, the list therefore takes
408 bytes per identifier and the index takes 432 bytes per identifier
plus 48 bytes per table. These layout estimates exclude allocator
overhead and extra snapshots.
A receipt separately retains a rebuilt signature and address on **every**
acceptance, including repeats, and can share the identifier with the index
on a first use. A node needs no receipts for membership checks.

### Checkpoints after every action

Use [Ordered.classified](lean/Cylor/OrderedActions.lean) to remember first
bodies, or `Ordered.consumed` when only membership matters. Both keep the
same signed inputs, compact transport and receipts as the hash rules.
Start at `Ordered.Snapshot.init ⟨chain, application⟩ key` and retain that
whole snapshot at each block where a fork may start. Each acceptance
prepends one receipt. The index never reads the receipt list.

```lean
import CylorOpenSSL
import Cylor.OrderedActions
open Cylor Cylor.Crypto Cylor.Crypto.V3.Actions
open Cylor.Crypto.V3.Actions.Ordered

def onAction (s : Ordered.Snapshot Bytes Classified.Receipt)
    (identifier body payload : Bytes) : IO (Ordered.Snapshot Bytes Classified.Receipt) :=
  Ordered.advance classified openSSL s ⟨⟨identifier, body⟩, payload⟩
```

**Worst case.** The [2–3 tree](lean/Cylor/ActionIndex.lean) stores one
or two keys per node. The subtrees on either side of a key contain only
strictly smaller or strictly larger identifiers. All children have the
same height. An empty tree has height zero. At height `h` there are at
least `2^h − 1` keys. Write `H = ⌊log₂(n + 1)⌋` for `n` distinct keys
in the input checkpoint. `Index.size_install` proves that a first use adds
one key and a repeat adds none.

| Operation | Whole-key comparisons | Tree nodes copied or allocated |
|---|---:|---:|
| Lookup, hit or miss | ≤ 2H | 0 |
| Install an existing key | ≤ 2H | 0 |
| Install a fresh key, including immediately after restore | ≤ 2H | ≤ 2H + 1 |

`Index.work` bounds the counters of the executable search. Each level
compares at most two keys and descends once. A miss with a value to
install rebuilds just that path. A full node may split into two and send
a separator up one level. A split at the root adds one more node.
All other children, keys and values are passed by reference. Even if every
ancestor is still live and no constructor can reuse memory, this already
charges every replacement. The bound covers tree constructors, independently
of compiler reuse. It excludes temporary results, reference counting and
the later cost of releasing discarded branches. Inspection functions
`size` and `entries` traverse a tree and are outside the update.

For a query of length `L` compared with a key of length `K` sharing `p`
initial bytes, `order` visits at most `min(L, K, p + 1)` byte pairs.
It tests each pair with at most two byte inequalities and checks the
list end, so a prefix sorts before its extension. Even when all keys
differ only at the end, the search visits at most `2H × L` pairs, plus
the list-end checks. Long prefixes can be read again at each pivot.
Only a classified hit compares bodies, once, up to the first mismatch
or the end of the shorter body. A retry compares the entire body.
The chain still needs its existing length limits.

**Agreement.** `SameSet` and `SameMap` compare lookup at every byte string,
the domain, the whole transport state and the ordered receipt list.
The shapes and insertion orders can differ. `step_set` and `step_map`
prove simultaneous refusal or matching new snapshots. `replay_set` and
`replay_map` lift this to any continuation of any matching checkpoints.
`init_set` and `init_map` supply the starting pairs. This preserves every
verdict, certificate update, effect and classification. `replay_binding`
gives the first body across the cut, and `set_once` and `map_once`
rule out repeated effects. `step_refused` leaves the prior snapshot in
place through `advance`. `step_failed` and `replay_throwing` propagate
failure without returning a partial update. The caller keeps the previous
checkpoint until the whole result succeeds.

#### Measuring the cost of retaining each root

Run `make -C security action-checkpoints` on a 64-bit host.
[BenchCheckpoints.lean](lean/BenchCheckpoints.lean) is outside routine CI.
It starts each sample from a privately built index. The linear run releases
each previous root. The saved run retains the input to **every** operation
in a preallocated array through the end of the batch. All 128 first uses
advance one history, without a hash resize. Each repeat batch queries the
most recently added key or the oldest key 128 times. The maps also check
the exact 32-byte body on hits. The driver checks sizes and hit counts.

Mixed keys have the same 16-byte layout as the list benchmark. Ascending
keys encode the position in 16 big-endian bytes, so they share at least
13 initial bytes across these sizes. The numbers below are nanoseconds
per operation on an Intel Core Ultra 7 265K with Lean 4.15.0. Each cell
gives **hash / tree** for the median of seven batches divided by 128,
rounded down. Timing includes loop and checkpoint bookkeeping, and excludes
input generation, setup, signature verification, receipts, inspection and
teardown of retained versions.

| Keys | Count | Rule | Linear first | Linear recent | Linear oldest | Saved first | Saved recent | Saved oldest |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Mixed | 256 | set | 70 / 220 | 69 / 128 | 70 / 111 | 860 / 164 | 73 / 132 | 75 / 115 |
| Mixed | 256 | map | 90 / 221 | 105 / 160 | 106 / 142 | 913 / 169 | 107 / 161 | 108 / 143 |
| Mixed | 4,096 | set | 96 / 337 | 70 / 158 | 72 / 136 | 23,042 / 243 | 73 / 164 | 74 / 145 |
| Mixed | 4,096 | map | 126 / 336 | 106 / 193 | 108 / 166 | 22,678 / 266 | 108 / 196 | 111 / 168 |
| Mixed | 65,536 | set | 304 / 745 | 86 / 206 | 87 / 177 | 660,764 / 706 | 87 / 211 | 88 / 185 |
| Mixed | 65,536 | map | 328 / 840 | 120 / 252 | 128 / 211 | 644,912 / 922 | 125 / 253 | 134 / 224 |
| Ascending | 256 | set | 80 / 400 | 69 / 245 | 69 / 227 | 343 / 343 | 73 / 248 | 73 / 232 |
| Ascending | 256 | map | 111 / 402 | 105 / 274 | 105 / 255 | 377 / 345 | 108 / 276 | 108 / 258 |
| Ascending | 4,096 | set | 134 / 575 | 69 / 338 | 69 / 307 | 22,420 / 533 | 75 / 340 | 74 / 312 |
| Ascending | 4,096 | map | 137 / 573 | 108 / 389 | 106 / 359 | 22,007 / 539 | 109 / 386 | 109 / 348 |
| Ascending | 65,536 | set | 549 / 811 | 78 / 427 | 84 / 479 | 660,550 / 805 | 89 / 441 | 92 / 486 |
| Ascending | 65,536 | map | 704 / 821 | 125 / 537 | 129 / 613 | 667,621 / 924 | 123 / 533 | 131 / 609 |

At 65,536 mixed keys, saving every root raised a fresh hash set update
from 304 to 660,764 ns. A fresh tree set update took 706 ns with the
same checkpoints. For an unshared table, the hash indexes were faster
in these runs. On repeats, the trees paid for each comparison along the
search path, especially with long shared prefixes. These timings measure
the index in isolation on a shared host. They give no bound on the time
for a full transaction.

**Retained storage.** The benchmark walks live versions outside the
timer and uses object addresses to count a shared object only once.
For a single initial root it reports container bytes, divided here by
the number of keys. The other columns measure the extra bytes of keeping
all 128 prior roots over keeping only the final root, divided by 128
and rounded down. They include eight bytes per saved root pointer.
The set and map have the same container sizes on first uses.

| Keys | Count | Live bytes/key, hash | Live bytes/key, tree | Extra/checkpoint, hash | Extra/checkpoint, tree |
|---|---:|---:|---:|---:|---:|
| Mixed | 256 | 48.19 | 36.50 | 4,152 | 348 |
| Mixed | 4,096 | 48.01 | 34.12 | 65,592 | 513 |
| Mixed | 65,536 | 48.00 | 35.32 | 1,048,632 | 643 |
| Ascending | 256 | 48.19 | 39.94 | 4,152 | 412 |
| Ascending | 4,096 | 48.01 | 40.00 | 65,592 | 572 |
| Ascending | 65,536 | 48.00 | 40.00 | 1,048,632 | 732 |

After a repeat, either tree and the hash map needed just the eight-byte
pointer. The hash set also retained a 24-byte table header. The tree
nodes request 40 or 64 bytes on this build. Hash entries request 32 bytes,
plus the table and array costs given above. These counts exclude allocator
overhead and the fixed array header for the collection of saved pointers.
Add 384 bytes per 16-byte key and, in either map, 768 bytes per 32-byte
body for Lean list cells. Those bytes can be shared across roots.
The separate receipt log still grows on repeats.

As a check on sharing, the driver revisits the 128 saved tree maps,
tests lookup on both sides of every insertion and compares the distinct
live node count against the starting count plus the executable node
charges. This is a native test of representation sharing. The Lean bounds
above concern the operations of the algorithm.

## What Lean proves

These hold for every pair of deterministic digest functions and every
profile. The [audit](lean/ProofAudit.lean) pins them.

**`accepted_iff`: an accepted payload is a cut of a valid signature.**
`step` accepts with `address` and `signature` exactly when

- the pinned key decodes,
- `V3.verify` accepts `signature` for this context and message at `address`,
- the payload is `signature` without its first `k` certificates, for some `k` below the depth, and
- those `k` certificates are, byte for byte, the first `k` that the chain holds.

So a compact acceptance is a detached acceptance at the same address
(`compact_detached`). Every certificate it reused is, byte for byte, a
certificate of that accepted signature.

**`compact_certified`: every certificate carries what the signer signed,
or a forgery is named.** Pin the key of a signer, take any of its signing
traces and let the chain hold any bytes. If `step` accepts, then one of
two things holds.

- Each parent certificate of the rebuilt signature, the reused ones
  included, names a child invocation in the signer's log at the path it
  opens, and it carries the signer's own disclosure and descriptor for
  that child.
- One record of the rebuilt signature is a forgery (`ForgedIn`).

So a certificate with a position, disclosure or descriptor that the
signer did not sign at that path is accepted only with a forgery. The
statement is about what the certificate says. It does not compare the
certificate's XMSS signature with the bytes the signer released, and it
does not say where the bytes came from.

### When two signatures share a certificate

[`shared_certificate`](lean/Cylor/SharedCertificate.lean) starts with
two detached acceptances under any two pinned keys, using the same pair
of deterministic digests. Suppose the same certificate bytes occur at
any depth in each signature. Then the profiles, instance values `N` and
paths **through the digit of that certificate** agree, or there is a
`LinkCollision`.

The certificate contains the child's endpoint at byte offset 68. The
next record, even a message record at digit zero, must reach that
endpoint with at least one link. Each final link hashes a frame carrying
the profile, `N`, the path to the child and a chain value. Equal frames
give equal fields. Two different frames reaching this endpoint give two
distinct inputs with the same SHA3-512 output.

`reused_prefix` applies this to the last certificate of a nonempty
prefix reused by `step`. If the held prefix came from a signature
accepted under another key, a different profile or instance value
therefore requires a link collision. **Arbitrary pinned keys can share
an instance value.** They can contain different root descriptors, so
agreement on the three fields does not identify the whole key.
For keys [generated from different seeds](SETUP.md#proofs-and-working-set),
`Instance.instance_collision` traces equal instance values to a collision
in HKDF-Extract or equal outputs of the instance expansion under distinct
extracted keys.

### When a shared path gives the same bytes

[`compact_prefix`](lean/Cylor/CertificatePrefix.lean) fixes one signer's
pinned key and one signing trace. Take two accepted payloads, even from
different stores. If their addresses agree on the first `k` digits,
with `k` below the depth, the first `k` certificates of the rebuilt
signatures agree byte for byte, or one of two events occurs.

- `Forged` locates a `ForgedIn` record in one of those signatures. The
  slot never signed the input that verifies.
- `SecondSignature` locates a position within the shared prefix. The
  two certificates there carry different XMSS signatures. Both verify
  under the same block key at the same leaf on the exact child input
  recorded in the signer's log.

The [one-time rule](ALLOCATOR.md) holds throughout the trace. The log
fixes one input per position, including interrupted calls. A second
signature on a logged input falls outside the forgery event.

`verified_prefix` gives the same result for detached signatures.
Suppose the chain holds the first signature's prefix and the second
signature shares those `k` digits. In the absence of both events,
`step_shared_path` proves that cutting the second signature after those
`k` certificates succeeds and returns its exact bytes and address.
`rebuild` still uses the held bytes and `step` verifies the whole result.
If the same slot has different certificate bytes, the chain keeps the
first set it adopted. The sender can always send the other signature whole.

### When a digest call fails

`step_failing` and `step_failAt`: a failed digest call never changes a
verdict or a state.

```lean
step flaky st ctx M payload = none ∨
  step flaky st ctx M payload = some (step hashes st ctx M payload)
```

`flaky` fails on some inputs and answers as `hashes` does on all others.
The step then fails, with no verdict and no state, or it returns exactly
the verdict and the next state of the run without failures. A refusal
never comes from a failure. The same is shown for a provider with a state
and errors, which is what `IO` is (`step_throwing`), and with a count: if
call number `n` fails and no other, the step fails exactly when the run
without failures makes more than `n` calls (`step_failAt`). So a failed
call is never passed over. `replay_failing`, `replay_throwing` and
`replay_failAt` say the same for a whole history: a failed replay returns
no verdict for any transaction. The
[verifier's note](VERIFY.md#what-lean-proves) has the three providers
side by side and how the result is carried up from the provider.

### Other results

| Result | Statement |
|---|---|
| `step_refused`, `step_key` | A refused payload returns the same state. The key never changes. |
| `step_detached` | A payload of full length is judged as the offline verifier judges it, whatever is held. |
| `step_cut` | If the offline verifier accepts a signature and the chain holds its first `k` certificates, the payload without `k` or fewer of them is accepted at the same address and rebuilds the same bytes. |
| `step_next` | The next state depends on the accepted signature, not on how it was cut. |
| `sent_inj`, `omitted_iff` | Two different `k` below the depth give different payload lengths. |
| `sent_sizes`, `sent_example`, `state_example` | The lengths in the sizes of [§7](../docs/cylor-xmss-spec.md#7-capacity-cost-and-the-2048-example). For `0x22`: 28,137, 18,648 and 9,160 bytes sent, 19,373 bytes held. |
| `step_adopts`, `step_forward`, `replay_forward` | A later slot is adopted. The held path never moves back, in one step or in many. |
| `replay_init` | After any replay from an empty state, the chain holds no certificate, or exactly the certificates of a signature accepted in that replay, and its path is that signature's address without the last digit. No accepted signature has a later slot. |
| `replay_index`, `replay_attributed` | The verdict at an index is what `step` answers on the transaction at that index, from the state after the transactions before it. A signature returned there is accepted by the offline verifier for the context and message of that transaction. |
| `replay_append` | Replaying two histories in a row is replaying the first and going on with the second from the state the first ends in. So a reader that starts from the stored state of a block gets the verdicts and the state of a reader that started earlier. |
| `replay_refused` | A refused transaction can be dropped from a replay. |
| `step_failed` | With a provider that can fail: if the verifier fails, the whole step fails. There is no verdict and no state to store. |
| `step_related`, `replay_related` | A step and a replay keep every relation between two providers that `pure` and `bind` keep. The results on failing providers are choices of that relation. |
| `compact_authentic` | Pin the key of a signer and take any of its signing traces. If `step` accepts, the signer entered XMSS for exactly this context and message at the returned address, or one record of the rebuilt signature is a forgery. This is [`verify_authentic`](VERIFY.md#what-lean-proves) on the rebuilt bytes. |

## Where the proof stops

- **Digests are functions.** As for the [offline verifier](VERIFY.md#where-the-proof-stops):
  the theorems on accepted payloads take pure digest functions and the
  executable runs the same `step` with OpenSSL in `IO`. `step_throwing`
  relates the two runs, on the assumption that a call that answers
  returns the modelled digest. A provider that answers with a wrong
  digest is not covered.
- **The chain is not modelled.** Lean shows that `step` is a function of
  its arguments. That nodes agree is
  [the chain's part](#what-the-chain-must-guarantee). No consensus model
  is built: a model of an invented chain would say nothing about a real
  one.
- **Transport replays.** `step` accepts the same signature as often as
  it is sent, and one signature has one payload per `k`. The signer can
  also sign one action at two positions, which gives two signatures. So
  neither the payload nor the signature identifies an action. The
  [application rule](#applying-a-signed-action-at-most-once) consumes
  the signed identifier together with the effect
  ([§8](../docs/cylor-xmss-spec.md#8-security-properties-and-limits)).
  `step` does not filter by position: that would refuse late signatures
  the signer did make.
- **A damaged store is not repaired.** If a stored certificate is
  altered, payloads that rely on it are refused. Nothing is accepted
  that the offline verifier refuses, and whole signatures still verify.
  The node's verdicts on short payloads now differ from the chain's. The
  store is replaced only by a signature from a later slot than the stored
  path names. When
  the altered bytes are a certificate's first four, that can be late or
  never. With a first digit of `b` or more no slot is later, and every
  payload of the root must be sent whole from then on. With such a digit
  further down, payloads carry the certificates from that level on until
  the path above it moves to its next position. `step` has no way out. A
  node whose copy is damaged gets the chain's state back from an
  authenticated copy, or by replaying the root's history from its key. It
  must not start from an empty state and go on: it would then hold other
  certificates than the chain. If the state all nodes agree on is
  damaged, only a change the whole chain agrees on resets it.
- **No hardness bound.** These proofs quantify over arbitrary deterministic
  digests. They give no bound on collisions, forgery or a second XMSS
  signature on a logged input. Neither XMSS event is proved hard for
  [RFC 8391](README.md#conditions-and-open-ends).
- **Out of scope.** What a chain charges for state, how it names a root
  in a transaction, and how a root's key gets pinned.

## What the comparison with Python covers

[test_compact.py](model/test_compact.py) sends every payload to the
native Lean driver and to [`chain.Root`](model/chain.py), an independent
model of the five rules on top of [`cylor.verify`](model/cylor.py). Both
must give the expected address or refuse. An accepted payload must
rebuild the signer's detached signature byte for byte on both sides, at
the digest count of an offline verification. After every step the two
states must be equal. After a refusal the state must be the one before.
A reader's history goes through Lean's own `replay` in one call and
through the model's: the same addresses, signatures and final state.

| Run | Steps | Replayed transactions | Wall time, 20 cores |
|---|---:|---:|---:|
| `make -C security crypto` | 347 | 32 | 7 s |
| `make -C security compact` | 1,105 | 1,000,067 | 62 s |

The second run is part of `make -C security check`. CI runs the first.

- **First use.** With nothing held, both shorter cuts are refused and
  the detached signature is accepted. The chain then holds 19,373 bytes.
- **Steady state.** The 9,160-byte message record alone, with a gap, out
  of order and on both sides of the block boundary 1,023 to 1,024.
- **One signature, every cut.** The same bytes and the same state for
  each `k`, in profiles of 1, 2, 3 and 16 levels.
- **Both slot rollovers.** At `(0,1,0)` the record alone is refused and
  the 18,648-byte cut is accepted. At `(1,0,0)` only the detached
  signature is accepted. Then a gap of 2,045 bottom slots and the last
  position `(2047,2047,2047)`.
- **Late signatures from a closed slot.** Refused as a record alone.
  Accepted with their own certificates, also when only the root
  certificate is reused. The held path stays.
- **Restoring an earlier state.** Two branches from one block. A payload
  that relied on the dropped branch is refused, then sent longer. Both
  branches end with the same held bytes.
- **Two nodes.** One kept the certificates of a dropped branch and one
  restored its state: the first accepts a payload the second refuses.
  Then two nodes that both restore the state of the fork block, one of
  them a new process that loads the stored bytes: the same verdicts and
  stored bytes, and the ones of a replay from the key.
- **A reader's replay.** From the pinned key and from two checkpoints,
  with and without the refused transaction: the same signatures and state.
- **A long history.** In the full run, one call of `replay` on 1,000,003
  transactions, three of them accepted. A `replay` that kept one stack
  frame per transaction ran out of an 8 MiB stack between 100,000 and
  200,000.
- **Missing, stale, damaged.** No certificate held, one of two held, the
  certificate of another slot, one flipped bit in a held certificate, and
  the same held bytes cut one byte early.
- **A store that is not repaired.** The first digit of the held path set
  to 2,048, to 2^32 − 1 and to 5. Whole signatures are accepted. With the
  first two the store is never replaced, up to the last position. With 5
  it is replaced by the first signature of a later slot. With the second
  digit set to 2,048, payloads that carry their own second certificate
  are accepted, and the next root position replaces the store.
- **Getting the state back.** A replay of the chain's history from the
  key gives the chain's state. A node that loads it answers as the chain
  does.
- **Another root.** Its valid payloads and its valid certificates, alone
  and mixed with this root's, under this root's key.
- **Damaged payloads.** One flipped bit, for each cut. The unaltered
  payload is then accepted from the unchanged state.
- **Wrong inputs.** Another context or message, lengths next to each
  legal one, an empty payload, another profile byte. Keys of another
  length, version, profile or instance value. Lean computes no digest for
  a payload of no known length.
- **Another version.** A key of the [256-bit candidate](../docs/cylor-xmss-256.md)
  and a signature that the candidate's verifier accepts. Both sides
  refuse them: the transport is version 3.
- **One failing digest call.** The driver fails one chosen call of a
  step, once: the first, the second, the last two and two between. For
  two accepted payloads, one of which replaces a held certificate, and
  for two that are refused after more than a thousand calls, each of the
  24 steps is an error with no verdict, and the stored state is the one
  before. With the failing call one past the last, the answer, the
  rebuilt bytes and the next state are unchanged. In a replay of four
  transactions, a failing call in any of them returns no verdict for any,
  and nothing is stored.
- **Provider failure.** With OpenSSL's null provider a well-formed step is
  an error and a payload of no known length is still refused.

The default run signs with the model's signer on profile `0x10`. For
`0x22` and 16 levels it uses keys without trees: real WOTS+ keys at the
leaves that sign and made-up digests elsewhere. The full run repeats the
`0x22` scenarios with the model's signer on the §9 root, where the first
payload is the published vector, and adds a second root from the model.

## What it costs

For profile `0x22`. The three figures are counted apart.

**Sent.** 28,137 bytes for the detached signature, 18,648 with one
certificate left out, 9,160 with both left out. Over a whole root in
order that is 9,164.6 bytes per message.

**Framing.** 0 bytes. The payload lengths differ for every `k`
(`sent_inj`). How a transaction names its root is the chain's choice. The
identifier `R` is 64 bytes.

**State.** 397 bytes for the key before the first signature. 19,373
bytes afterwards: the key and two certificates of 9,488 bytes as sent. In
general `5 + 64 + D + (d − 1)(68 + D + L)` in the letters of §7. A state
of 1,061 bytes, with only the position and descriptor of each
certificate, could not rebuild the detached signature. It is not built.

**Verification.** One check costs the digests of one offline
verification, for every cut. Rebuilding adds none. Leaving certificates
out saves bytes sent and no verification work. A verifier that trusted
the held certificates without checking them again would save two of the
three XMSS checks. It is not built.

| Payload | Held before | Bytes | SHA-512 | SHA3-512 | Per check |
|---|---|---:|---:|---:|---:|
| Detached signature at `(0,0,0)` | nothing | 28,137 | 10,458 | 4 | 9.6 ms |
| Detached signature | its certificates | 28,137 | 10,458 | 4 | 9.3 ms |
| One certificate left out | its certificates | 18,648 | 10,458 | 4 | 9.4 ms |
| Both certificates left out | its certificates | 9,160 | 10,458 | 4 | 9.5 ms |
| Detached signature at `(2047,2047,2047)` | nothing | 28,137 | 10,008 | 6,145 | 29.8 ms |
| Detached signature | its certificates | 28,137 | 10,008 | 6,145 | 30.0 ms |
| One certificate left out | its certificates | 18,648 | 10,008 | 6,145 | 30.0 ms |
| Both certificates left out | its certificates | 9,160 | 10,008 | 6,145 | 30.0 ms |

Each time is one observation: 200 checks in one native process on the
machine of the [setup measurements](SETUP.md#observed-setup-costs). A
check rebuilds, verifies and computes the next state. Only the rows with
nothing held replace certificates. In the others the chain already holds
the certificates of the signature and the state stays as it is. Storing
the state is not measured. `make -C security compact` prints the table.

## Plumbing

- The [driver](lean/crypto/CheckCompact.lean) keeps named states in memory
  and reads one command per line: `root`, `load`, `copy`, `step`,
  `replay`, `time`, `dump` and `quit`. A field is a decimal byte count on
  a line, then the raw bytes. A `step` answers `valid` and the digits, or
  `invalid`, then the SHA-512 and SHA3-512 call counts, then the rebuilt
  signature.
- `step NAME N` and `replay NAME COUNT N` fail digest call number `N` of
  that command, once, counted from 0 as `failAt` counts in the proofs.
  The driver then answers `error` and stores nothing. The failing
  provider exists in the driver only.
- The test ends the driver with `quit`, not by closing its input. Where
  Python forks its workers, they hold a copy of that pipe.
- `load` sets any state, also one no run of `step` reaches. The damaged
  and foreign stores of the comparison come from it.
- [`compact.py`](model/compact.py) has the byte counts and the cut.
  [`chain.py`](model/chain.py) has the state and the five rules.
- `make -C security crypto` needs the
  [native dependencies](README.md#native-digests-and-v3-derivations).
  `make -C security lean` checks the proofs alone.
