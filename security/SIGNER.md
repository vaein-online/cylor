# Signing v3 documents

```lean
let some root ← Host.generate hashes p seed | …        -- public key and R
discard <| store.create root.bytes                      -- once per root

let .ok session ← Host.Session.open hashes store p seed | …
match ← session.sign ⟨context, message⟩ with
| .signature bytes => …   -- the v3 detached signature
| .exhausted => …         -- every position is spent, nothing was signed
| .refused => …           -- a field is too long, nothing was signed
| .closed => …            -- busy or already closed, nothing was signed by this call
| _ => …                  -- the session failed
```

`sign` takes the next position. Nothing in the signer selects an address.
Each child is certified by one XMSS call. Its certificate is stored and
copied into every later signature.

Several threads may call `sign` on the same session. Each call tries to
take the machine in one atomic exchange (`swap none`). While one request
holds it, another gets `closed` without reaching storage or XMSS.
The active request continues. A signature, `exhausted` or `refused` puts
the machine back.

`closed` alone cannot tell you whether the session is busy or has failed.
Wait for the active request to finish before retrying. If it failed, stop
the old signer before opening a new session. Opening fences the old owner.

## What you write

The signer needs one thing from you, a [`Store`](lean/crypto/CylorSigner.lean)
for the root. Each operation is atomic.

| Operation | Contract |
|---|---|
| `create publicKey` | Exclusive creation with an empty branch. `false` when a record exists. |
| `acquire` | Start a new owner generation and return it with the stored key and branch. Every earlier generation is fenced from then on. Return nothing when the record cannot be trusted. |
| `owns generation` | Whether this generation is still the owner. |
| `commit generation expected next` | Replace the branch `expected` by `next` for the current owner. Answer `acknowledged` only when `next` is durable, `fenced` when another generation owns the root, and `uncertain` otherwise. |

The store keeps the branch as a value. It holds each active child's
counter and exact certificate. The signing bench uses a store
in memory. The [local research store](LOCAL.md) also exercises recovery
in a fresh process. It cannot detect a restored snapshot. A live signer
still needs the [protected backend](BACKEND.md).

## What happens on one request

The host runs a pure [machine](lean/Cylor/Signer.lean). It reports what
happened and the machine names the one effect to do next.

| Host reports | Machine answers | Host does |
|---|---|---|
| `sign request` | `persist burn` | build what the call needs, then `commit` the reservation |
| `wrote acknowledged` | `reserved address` | ask the store `owns` |
| `enter` | `call q` | one XMSS call on that leaf |
| `returned record` at a document | `signature bytes` | check the encoding and release |
| `returned record` at a child | `persist install` | `commit` the child with this record |
| `wrote acknowledged` | `persist burn` | continue one level down |

The order is that of [§6](../docs/cylor-xmss-spec.md#6-state-rollover-and-failures).
Before a position is reserved, the host prepares the trees and checkpoints
of the signing slot, the child descriptor if the call certifies one,
and the framed bytes. A failure there spends nothing. The reservation is durable before
XMSS starts. A lost reservation costs one position. A lost installation
costs the child's whole subtree, since the parent position is already
spent and its certificate is never signed twice.

When a write is `uncertain` or `fenced`, when `owns` says no, or when the
provider or the store throws, `sign` replies `storageError` or
`lostOwnership`, or fails. The session has no machine from that moment.
Every later request gets `closed` and makes no XMSS call. A new session
calls `acquire` and continues from whatever the store holds.

## Disclosure checkpoints

The [signer](lean/crypto/CylorSigner.lean) keeps each slot's trees and
[checkpoints](lean/Cylor/Checkpoints.lean) together in `Session.slots`,
in process memory. Each lookup drops slots off the requested path. A
session keeps at most one slot per level. A block switch within a slot
keeps the same chain.

Starting at the tail `z[b]`, the walk to the public endpoint `z[0]`
already costs `b` links. Save the value before each group of 32 links,
giving `z[b], z[b−32], …, z[32]`. Every v3 width is a multiple of 32.
For position `i`, let `d = b − 1 − i`. Read array entry `d / 32` (integer
division) and walk `d % 32` links from it. At position 0 this takes 31
links, at 31 none, at 32 another 31, and at the last position none.
Each new certificate uses its **parent's** chain. A certificate copied
from the branch needs no walk.

A new process starts with an empty cache. It loads the current branch
from storage and regenerates slots from the seed on first use. A plain
restart normally rebuilds only the bottom slot. At rollover it may also
need a parent. A slot signs only when its rebuilt descriptor matches
the stored public key for the root, or the stored certificate for a
child. The [PostgreSQL service](lean/postgres/CylorService.lean) can
retain an earlier list of slots alongside the active session and reuse
slot keys across owner generations. The per-session bound applies to
`cylorRef`. It does not bound the whole service process.

**Keep these values as secret as the seed.** The array costs `64 × b / 32`
bytes of digest payload per slot, or 12 KiB on a full `0x22` path. See the
[measurements](BENCHMARK.md#disclosure-checkpoints) for actual memory and
rebuild time. The existing assumption of private signer memory applies
even after a service stops or retires a root. Dropping a reference makes
no promise of erasure. Clearing just this array would leave the seed
material that can derive every point in the same process.

Only the endpoint and XMSS public keys enter `SlotKeys.descriptor`.
The host passes the [frame](lean/Cylor/SigningKeys.lean) the signing
slot's chain. Only the selected disclosure goes into the signed input
and record. The store takes the public key and branch, the machine tap
sees requests and returned records, and replies carry the usual public
bytes. None takes a cache. When `i + 1` is a multiple of 32, the selected
value itself becomes public in the normal way. Before release, even a
single later point would let a recipient recover earlier disclosures.

The [local publisher](REFERENCE.md#building-trees-in-parallel) and
[PostgreSQL service](POSTGRES.md#building-trees-in-parallel) can build
each tree on four cores.
The three extra jobs receive only subtree work. They finish before the
first store write for that call. [The comparison](BENCHMARK.md#shortening-pauses)
gives the equivalence argument and the cost of the workers.

## What Lean proves

The [audit](lean/ProofAudit.lean) checks these for every v3 profile. The
native run also trusts the [digest provider and toolchain](README.md#what-the-executable-trusts).

- `step_state` and `journal_state`. The allocation state changes only by
  replaying events on the [proven authority](ALLOCATOR.md). Every run has
  a journal of authority events, and `journal_admissible` makes it a
  checked trace.
- `requested` and `observed`. The calls that the machine asks its host to
  make are exactly the calls of that trace, in order. With the inputs
  computed from the key material they are the signing log of the
  [honest signer proof](lean/Cylor/TraceSigner.lean). A call that was
  entered and never returned is in the log.
- `call_reserved` and `reserved_by_ack`. A call is requested only from a
  reserved phase, and that phase is entered only by the acknowledged write
  of the planner's burn. `upcoming_call` says that the call which the host
  prepared before that write is the call it is then asked to make.
- `write_outcomes`, `stopped_waits` and `recover_resumes`. After an
  acknowledged or persisted write the authority holds exactly the branch
  handed to storage. An uncertain write stops in both cases. A stopped
  machine refuses every request. Another interrupt keeps it stopped on
  the same branch. Recovery gives the state that a new session loads.
- `signature_stored` and `activation_exact`. A released signature is the
  profile byte, the certificates of the stored branch and the returned
  record. An installed branch is the old certificates followed by the
  exact record that the call returned.
- [`build_endpoint`, `steps_le` and `read_build`](lean/Cylor/Checkpoints.lean)
  prove the same endpoint as the full walk and the same disclosure as
  `disclose` at every position, with at most 31 links per lookup.
  [`frame_cached`](lean/Cylor/SigningKeys.lean) preserves the exact XMSS
  input and header. [`cached_return_iff`](lean/Cylor/HonestRecords.lean)
  therefore gives precisely the same set of returned record bytes for
  every reservation. Together with `activation_exact` and
  `signature_stored`, this preserves the installed certificates and
  detached bytes. The host must supply the matching slot keys.
- [`frame_log` and `machine_log`](lean/Cylor/SigningKeys.lean). The bytes
  that the host frames for a requested call from the seed are that call's
  input in the signing log. `material_root` and `material_desc` tie the
  proof's key material to the public key, `R` and the descriptors that
  [setup](SETUP.md) builds.

## How cached certificates verify

The machine accepts opaque record bytes. [`Instance.HonestReturn`](lean/Cylor/HonestRecords.lean)
states what the host must supply when a call returns. Locate the plan's
slot and position. Use the same instance's slot keys and the generated
root identifier to frame the call. Append to that header the bytes
returned by a block in that slot for `Xmss.signReserved` on the reserved
state, epoch and framed input. `honest_return_exists` proves that every
sound plan has such a return with deterministic hashes.

The [branch invariant](lean/Cylor/HonestRelease.lean) starts with no
certificates. `Active` requires that each edge holds the exact bytes of
an honest child return for the path through that edge. `active_plan`
proves that planning keeps the certificates for the retained prefix,
including when it drops an exhausted child. The burn already satisfies
`Active`. Installation extends the path using the newly returned record.

`consistent_step` preserves the request and certificate conditions through
acknowledged writes, either outcome of an uncertain write, interruption
and recovery. `active_stored` applies to every durable branch reached
this way. `FromRoot.restart` lets a new generation resume from exactly
that branch. It relies on the [store contract](#what-you-write) for the
actual load and exclusive control.

Finally, `signed_child` and `signed_message` prove the record checks
using the selected block key, reserved leaf, disclosure and exact input.
`verify_records` joins the cached records and the message in wire order.
[`verify_release` and `verify_run`](VERIFY.md#what-lean-proves) apply this
to the detached bytes the machine releases. The [history publisher](HISTORY.md)
still verifies each new signature at runtime before appending a row.

## When a digest call fails

Fix the block, reservation, epoch and XMSS input. Each digest call may
fail or give the same answer as the deterministic provider.
[Lean proves](lean/Cylor/SigningFailure.lean) the following results for
the executable `Xmss.signReserved`.

| Theorem | Result |
|---|---|
| `signReserved_failing` | For failure by input, the outer `none` means provider failure. Success carries the exact deterministic result, including an inner `none` for a mismatched reservation. |
| `signReserved_throwing` | From every provider state, including the world of `IO`, an error or that same result. The provider may use the whole call history. |
| `signReserved_failAt` | Failing call `n`, counted from zero, fails the run exactly when the deterministic run makes more than `n` calls. Otherwise both the result and the count agree. |

`signReserved_shape` combines the stateful result with `sign_shape`.
For a matching reservation, success returns exactly the canonical XMSS
bytes of the expected length, decoding at the reserved leaf. The proof
follows the randomizer, the message hash, each WOTS+ chain start and every
chain step. Before reservation, [`frame_related`](lean/Cylor/SigningKeys.lean)
covers the disclosure, header and signed input for both record kinds,
given related child slot lookups. `slotKeys_throwing` rules out a
partially built slot on error. With that slot's cache,
`frame_cached_throwing` gives an error or the exact original frame.
The provider sees fewer calls on a warm lookup. A failure can only
interrupt a call that is still made.

These results concern returned values. Keeping a reservation spent after
an error requires the [store contract](#what-you-write) and recovery of
the latest branch. The host must stop on the error.

## What the tests check

`make -C security crypto` runs the first scenario of the
[signing comparison](model/test_signing.py), and `make -C security signing`
runs all four. Both are part of `make -C security check`. From the
repository root:

```sh
(cd security/lean/crypto && lake build checkSigning)
python3 -B security/model/test_signing.py -v          # one slot, 13 seconds
python3 -B security/model/test_signing.py --full -v   # all four, about a minute
```

The [bench](lean/crypto/CheckSigning.lean) keeps a store in memory across
sessions, disturbs writes on request and wraps the provider. Every
signature is compared byte for byte with the independent [Python signer](model/cylor.py)
at the same address and verified there. The seed is the public
[§9 seed](../docs/cylor-xmss-spec.md#9-reproducibility-checks) `00 01 … 3f`.

| Profile | Scenario | Observed |
|---|---|---|
| `0x00` | Fail link 33 while building a slot and the last lookup link at position 1 | Both sessions close before reservation. Neither position is spent. |
| `0x00` | Stored key with another root descriptor | The slot refuses before it reserves. Nothing is spent. |
| `0x00` | Open with another seed | Refused |
| `0x00` | Restart, then `(1)` | One call |
| `0x00` | Reservation lands, answer lost | `storageError` and no call. `(2)` is spent. |
| `0x00` | Reservation lost with its answer | `storageError` and no call. The position is still free. |
| `0x00` | Owner replaced after its reservation was acknowledged | `lostOwnership` at XMSS entry and no call. `(3)` is spent. |
| `0x00` | Second owner opens | The first owner gets `lostOwnership` at its next write and makes no call. |
| `0x00` | A second thread calls `sign` after the reservation of `(4)`. The provider fails inside XMSS. | The second thread gets `closed`. Nothing is released. The next owner starts at `(5)`. |
| `0x00` | The same overlap at `(5)` with a healthy provider | The second thread gets `closed`. The first signs once. The same session signs at `(6)`. |
| `0x00` | Fail the randomizer at `(7)` and a WOTS+ chain step at `(8)`, once each | Both calls throw and release nothing. Each session closes. The next successful signature uses `(9)`. |
| `0x00` | `(511)` | Signed once. Then `exhausted` with no call, also after a restart. |
| `0x00` | Two threads call `sign` 100,000 times each after exhaustion | Each gets `closed` or `exhausted`. After both finish, the session still answers `exhausted`. |
| `0x22` | First signature | 28,137 bytes with the published SHA-512, three XMSS calls |
| `0x22` | Cold restart, then `(0,0,1)` | One call. Both certificates are the stored bytes. |
| `0x22` | Reservation lands, answer lost | `storageError` and no call. `(0,0,2)` is spent. |
| `0x22` | `(0,0,1023)` and `(0,0,1024)` | Last leaf of block 0 and first leaf of block 1, same certificates |
| `0x20` | Installation of `(0)` lost | `storageError` after one call, then `closed`. The next owner signs at `(1,0,0)`. |
| `0x20` | `(1,0,511)` to `(1,1,0)`, answer lost | The installation landed. The next owner signs with the stored certificate and one call. |
| `0x20` | `(1,511,511)` to `(2,0,0)` | Three calls and a new first certificate |
| `0x20` | Stored certificate with another descriptor | Its slot refuses before it reserves. No call. |
| `0x20` | Owner replaced, then provider failure | No call at `(511,0,1)`. One lost call at `(511,0,2)`. The next owner signs at `(511,0,3)`. |
| `0x20` | `(511,511,511)` | Signed once. Then `exhausted` with no call, also after a restart. |

"One call" is what shows that no certificate was signed again. XMSS is
deterministic here, so equal certificate bytes alone would not show it.

Nothing selects an address. The bench reaches far positions with `skip`.
Each round is what an owner does that loses the answer to a reservation
which landed. The rounds run on the pure machine and write storage
directly, without the host, so they build no trees. Trees depend on the
seed alone, and the bench hands each new session the trees built so far.
The restart before `(0,0,1)` is cold and rebuilds them. The scenarios run
side by side. Times are from the
[machine of the setup measurements](SETUP.md#observed-setup-costs).

The thread checks exercise the native host. The Lean proofs cover the
machine one input at a time. For each overlap the bench waits at XMSS
entry until the other thread answers and checks that it sent no machine
input. After exhaustion the bench races the return of the machine. It
omits those repeated requests from the recursive replay and records the
final request after both threads finish.

At the end of each scenario the bench replays the inputs of the one
logical signer since key generation with `Signer.run`. A session that
storage has fenced is no longer that signer, so its inputs are left out.
Storage must hold the replayed branch and generation. The test pairs
every requested call with the provider's observations in order. It
checks the document, the model's `child_input` or `message_input`, tree
root and leaf number at the message hash. The failed randomizer stops
before that hash, so the test checks its 32-byte PRF index instead.
This is the tested side of `observed` and `machine_log`.

The test provider counts links during signing. On `0x22` it checks three
full builds and three 31-link walks on the first request, then a single
build and a 30-link walk after restart. The block switch takes zero
links at position 1,023 and 31 at 1,024. The [restart demo](model/test_reference.py)
also checks the 16 unreleased checkpoints of its Python slot against
local store images, replies and diagnostics, in raw bytes and hex.
The [recovery test](model/test_store.py) also checks a two-level
publisher with 32 unreleased points, a certificate and signed rows.
These scans cover the test traces. Record equality covers all positions.

### Compare complete slots with the previous signer

This extra comparison uses two Lean builds and the independent Python
signer. Use the bundled pre-change source snapshot.

```sh
mkdir -p security/.build/before
tar -xzf security/baselines/7b8fe7c.tar.gz -C security/.build/before
(cd security/.build/before/lean/crypto && lake build checkSigning)
(cd security/lean/crypto && lake build checkSigning)
python3 -B security/model/compare_signing.py \
  security/.build/before/lean/crypto/.lake/build/bin/checkSigning
```

[The comparison](model/compare_signing.py) checks every byte and verifies
each address through a full `0x02` slot (including the block switch) and
a full bottom slot of `0x20`. Both runs restart cold at 32. The latter
continues through a bottom rollover, burns intervening positions and
crosses an upper rollover. It compares the two Lean stores at restarts,
new certificates and the end, and checks the exact link count per request.
All 2,564 signatures matched.

## What is assumed

- The store meets the contract above. It never acknowledges a write
  that is not durable, never returns an older branch, and fences every
  earlier generation at `acquire`. The proofs take the write outcome as
  an input. They say nothing about a store that lies.
- One process holds the seed for a root. Callers leave the session's
  machine and cache to `sign`. A fenced owner stops at its next write or
  at XMSS entry. The store cannot stop a call that was already entered
  when the next owner acquired. That call still finishes on its own
  reserved leaf and may run after the new owner's first calls. Stop the old signer
  before `acquire`, as [handoff and recovery](BACKEND.md#handoff-and-recovery)
  require.
- `open` takes ownership first and then checks the stored key. An open
  with the wrong seed or profile fails, and has still fenced the previous
  owner.
- As with cached XMSS trees, the host must keep the slot material intact.
  The descriptor check compares the public endpoint. It cannot detect
  a later substitution of an interior point, which could expose a wrong
  disclosure and spend a position on an invalid signature. The signer
  trusts the same process memory as before. Rechecking just the points
  would add links and still leave the other signing material exposed to
  memory corruption.
- A successful SHA-512 or SHA3-512 call gives the specified digest.
  The signer has no independent digest against which to check a wrong
  answer. Lean computes HMAC from SHA-512.
- At opening a session checks the profile and instance identifier of the
  stored key. It checks a descriptor only for a slot that it signs under.
  It does not verify the signatures in the stored certificates. The
  released signature is checked for its exact encoding only.
  [Offline verification](VERIFY.md) checks the signature separately.
  The [history publisher](HISTORY.md#publication) verifies before append,
  and the [PostgreSQL service](POSTGRES.md#what-the-checks-show) checks
  active certificates before starting an owner.
