# What an accepted history proves

Three readers of the [public example](../docs/cylor-xmss-history.md#what-a-reader-learns)
hold the same head, count 7 and commitment `C[7]`. The checked theorems give
each of them a different statement.

| Reader | Accepted | Index 0 to 3 | Index 4 and 5 | Index 6 |
|---|---|---|---|---|
| Alice | 0 through 6 | entered | entered | entered |
| Ben | 0 through 3, then 6 with a bridge | entered | claim only | entered |
| New reader | 6, adopted | no statement | no statement | entered |

- **entered**: the signer entered XMSS on this exact document, at the
  verified address, under the context naming this index and the commitment
  before it. The only alternative is a forgery among the XMSS records of
  this record's own decoded signature.
- **claim only**: the reader hashed one address and one digest for this
  index. This reader's evidence establishes no signature, document or
  signer action there.
- **no statement**: an adopted head gives this reader no claim, record or
  signature for the indices below it.

Add the signer's publication policy. Every **entered** record was then
signed over the signer's own commitment at its index. Unless a step frame
the reader hashed collides with one of the signer's, the claims below it
are the claims the signer committed, Ben's 4 and 5 included. Ben's
evidence still establishes no signature for them.

Add the [executable publisher](PUBLISHER.md) as the signer. It enters
XMSS for every row it commits.

| Index | What follows |
|---|---|
| Ben's 4 and 5 | Each claim names the address and the document digest of an entry in the publisher's signing log. Ben still holds no signature for them. |
| 6, the newest record | Index 6 is not committed yet. Or its claim is the claim of the committed row. Or the publisher's log holds another entry for index 6, and the committed row records that one. |

Both rows hold unless an accepted record holds a forgery. The first also
needs that no step frame Ben hashed collides with one of the publisher's.

Treat the newest record as signed. Treat its claim as committed once
this reader accepts a later record on top of it, linked or bridged. A
later record that only verifies is not enough: it can end in a conflict.

## Use the theorems

```lean
import Cylor
open Cylor Cylor.History Cylor.Wire

example {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} {c : Reader.Checkpoint} {xs : List Reader.Entry}
    (pinned : Pinned S H p D R cfg)          -- the reader's key, domain and local checks
    (accepted : Reader.Represents cfg c xs)  -- the records it accepted, newest first
    (full : Reader.complete cfg c) :         -- it reports a complete prefix
    ForgedAmong S H p D R xs ∨ ∃ claims,
      Opens H p D cfg c xs 0 (Publisher.genesis D) claims ∧ claims.length = xs.length :=
  checked_prefix pinned accepted full
```

Read the result as: one of these records holds a forgery, or the head
opens from genesis with one verified record for each claim. Save the
example as a file in `security/lean` and run `lake env lean` on it.
`make -C security lean` builds and [audits](README.md#check-the-lean-proofs)
every theorem named below.

An **opening** ([`Opens`](lean/Cylor/Accepted.lean)) lists one claim for
each index, oldest first, and hashes to the head. A verified record adds
its claim together with the signer's entry into XMSS. A skip adds its
claim and nothing else.

Here **hashed claims** means the claims incorporated into the accepted
history. [`grow`](lean/Cylor/Accepted.lean) ignores rejected inputs even
when checking them involved hashing. In the [public example test](model/test_packages.py),
record 6 verifies with either ordering of the two skip entries. The
reader returns `gap` for 5 then 4. Only 4 then 5 gives `bridged` and
adds those claims to the opening.

- `hashed_journal`: the claims a reader read from its accepted records
  and from the bridge bytes it was given form an opening, unless an
  accepted record holds a forgery.
- `Opens.unique`: two openings of one checkpoint are equal, or two of
  their step frames collide.

An opening is only that. It does not say the records passed the reader's
checks, and it constrains a skip only by the lengths its frame needs. The
reader's trace and its bridge check supply those.

## What is pinned

| Scope | In Lean | Meaning |
|---|---|---|
| Signer | `H : Honest` | The signer's whole XMSS log under one root, with at most one input for each position. Proved for allocator traces and publisher runs. An operational assumption for any other signer. |
| Signing key | `H.R` and `H.desc []` in `verifyFrom` | Root identifier and top descriptor of the trusted v3 public key. |
| History domain | `D.root`, `D.app`, `D.hash` | Exact application bytes inside the signed context. Root identifier inside the genesis, document and step frames. One hash with 64-byte output. |
| Revision | The labels `history-init-v2`, `history-message-v2`, `history-document-v2`, `history-step-v2` | A context with any other label is no revision 2 statement (`context_label`). For fitting contexts and U384 indices, `context_inj` separates applications, indices and predecessors. |
| Profile | `p`, and `S.b ≤ 256 ^ 4` | Width and depth of addresses, and the size of a skip entry. Positions in a slot fit U32. |
| Verifier | `R : Reading S p`, `Pinned.verify` | The package decodes canonically. Each XMSS record keeps its decoded position and disclosure and the canonical bytes of its descriptor. Only the form of a decoded XMSS signature is left to the scheme, one to one. `Reading.concrete` is the reading of the real v3 verifier. |
| Starting checkpoint | `start` and `origin` in `Opens` | Index 0 with genesis, or the index and signed predecessor of the adopted record. |
| Logical index | `e.k < 256 ^ 48` | The U384 index inside the signed context. |

`Pinned` is an acceptance contract for these fixed parameters. It does
not relate the reader's stored key bytes to `H`, the scheme's dimensions
to the profile, `D.root` to `H.R`, or a publisher's configured root to the
signer's root identifier. A deployment establishes those. The proofs do
not use them, so nothing here depends on the root identifier being
collision resistant.

## The statements

Every reader row assumes `Pinned`. `record_entered` and `bridged_step`
carry the alternative `Forged`: a forgery in that one record. The rows
about a checkpoint or a run carry `ForgedAmong`: a forgery in one of the
accepted records. The table leaves both out.

| Theorem | Premise | Consequence |
|---|---|---|
| `record_entered` | The local check's contract holds for one record (`Authenticated`) | The signer entered XMSS on its exact document, at the address written in its decoded signature, under the context for its index and predecessor. |
| `checked_prefix` | A trace of a complete checkpoint | An opening from genesis with one verified record for each claim. Uses no collision assumption and no policy. The order is that of the indices. The signer's log carries no time. |
| `bridged_step` | One `bridged` transition | Some canonical list of skip entries, in strict physical order, hashes from the reader's head to the arriving record's signed predecessor. The arriving record is entered. The skipped indices get no signing conclusion. |
| `bridged_prefix`, `Opens.covered` | A trace of a checkpoint that was never adopted | An opening from genesis with one claim for every index. A covered index has an entered record. Every other index has no record in this reader's trace. |
| `journal` | A trace of any accepted checkpoint | Some opening from genesis, or from the adopted record's index and signed predecessor. |
| `hashed_journal` | A run of the reader over any inputs | The claims it hashed, read from the accepted records and the bridge bytes it was given, form an opening of its final checkpoint. |
| `Opens.unique` | Two openings of one checkpoint, over any traces | The same start. The same origin and claims, or a collision between their step frames. |
| `Opens.anchored` | Any opening and the policy | Every verified record was signed over the ledger's commitment at its index. An adopted start is a commitment of the ledger. Uses no collision assumption. |
| `Opens.on_ledger` | Any opening, the policy and a framed ledger | Below each verified record, the opening's claims are the ledger's claims, or a step frame of this opening collides with one of the ledger. |
| `hashed_on_ledger` | A run of the reader, the policy and a framed ledger | Both results above for the claims the reader hashed. |
| `accepted_on_ledger` | A trace, the policy and a framed ledger | Both results for some compatible opening. It need not be the one the reader hashed. |
| `hashed_or_cause` | A run of the reader and a framed ledger | `hashed_on_ledger`, with a policy violation as a third alternative. |
| `published` | A run of the reader. The contract holds for the signing log, profile, root bytes, hash and one application of a run of the [executable publisher](PUBLISHER.md) | `hashed_on_ledger` with the run's committed rows as the ledger. `Publisher.trace` and `Publisher.on_chain` prove the policy for every command stream. |
| `Entered.placed` | The policy, a signer that enters XMSS for every committed claim (`LedgerEntered`), and one statement that entered XMSS | `Placed`: the statement names the next free index, or its claim is the committed claim, or the ledger records another entry for that index (`Resigned`). Uses no property of the hash. |
| `Opens.placed` | Any opening, the policy and `LedgerEntered` | Every verified record is `Placed` at its verified address, the newest included. The second and third outcomes exclude each other (`Resigned.other`). |
| `Agrees.entered` | Agreement with the ledger below the verified records, every record signed over the ledger's commitment at its index (`Anchored`), and `LedgerEntered` | Every claim below a verified record names the address and the document digest of an entry in the signer's log. The address has U32 digits, so the claim's bytes name it alone. A skipped index is included. |
| `hashed_entries` | A run of the reader, the policy, `LedgerEntered` and a framed ledger | `Opens.placed` for the claims the reader hashed. `Agrees.entered` for them too, unless a hashed step frame collides with one of the ledger. |
| `published_entries` | The premise of `published` | `hashed_entries` with the run's committed rows as the ledger. `Publisher.ledger_entered` proves `LedgerEntered` for every command stream. |

`LedgerEntered` and `Resigned` concern the signer's log alone. They give a
reader no signature bytes. They do not say that the bytes a row stores
verify, or that those bytes came from the row's own signing call.

A claim holds an address and a digest. For one domain and context with
fitting fields, two different documents with one digest give two distinct
document frames with equal hashes
([`document_binding`](lean/Cylor/History.lean)).

## The four causes

Suppose the claims incorporated below an accepted record differ from
the signer's ledger. Then at least one of the first three rows holds.

| Cause | In Lean | What rules it out |
|---|---|---|
| Fresh signature forgery | `Forged`: one of the XMSS records of an accepted record's decoded signature verifies under a key of a slot the signer opened, on the input the verifier computed, and that slot never signed this input | [Conditional on KDF and one-key XMSS bounds](REDUCTION.md). |
| Collision in the evaluated frames | `Collides`: a step frame the reader hashed and a step frame of the ledger differ and have equal hashes | A hypothesis on SHA3-512. Unproved here. |
| Signer violating the publication policy | `Violation H D ledger`: a revision 2 statement entered XMSS for an index past the next free one, or over a commitment that is not the ledger's | Proved for the executable publisher. An operational assumption for its storage and for any other signer. |
| Missing evidence | `Journal.skip` adds a claim without a record. `Opens.covered` gives no record in this reader's trace outside coverage. No signer-side conclusion follows, and no fault. | Nothing. Only checking the signature supplies it. |

The alternatives are inclusive. The theorems attribute nothing: a
violation may concern another entry of the signer's log, a forgery any
accepted record, a collision any pair of frames. Missing evidence is the
absence of a conclusion and is never reported as a fault.

**Why the forgery is located.** [`XmssForgery`](lean/Cylor/Scheme.lean)
only says that a forged signature exists. For a working scheme that is no
event, since the key owner could always compute one. [`ForgedIn`](lean/Cylor/Unforgeable.lean)
names a record of the accepted signature. It is false whenever every
record carries an input the signer logged in that slot (`ForgedIn.absent`).
`extract_located` proves the located form. The older theorems with
`XmssForgery` follow from it and say less.

## What does not follow

- **A signature for a skipped index.** Three statements, kept apart.
  1. A bridge alone is no evidence of signing.
  2. The abstract policy makes the ledger hold a claim for every earlier
     index and demands no signing action for it. `unsigned_claim` gives a
     signer-side model that keeps the policy and enters XMSS for index 1
     over a claim at index 0, yet never enters XMSS for index 0.
  3. The executable publisher enters XMSS for every row it commits
     (`Publisher.ledger_entered`). So a skipped claim that is the
     publisher's names an entry of its signing log (`published_entries`).
     This is a statement about that log. The reader holds no signature
     bytes for the index, and nothing says the stored bytes verify.
- **A complete prefix from an adopted head.** The opening starts at the
  adopted index. With the policy, the facts below it are that the ledger
  holds a claim for every earlier index and that the signed predecessor is
  the ledger's commitment there. [`incomplete_stays`](READER.md#what-the-proofs-cover)
  rules out a later upgrade.
- **That the newest record was committed.** A crash explains why.
  1. The publisher signs a document for index 6 and stops before the commit.
  2. After restart it signs for index 6 again, at a new address, and
     commits that row.

  Both signings keep the policy, and both are entries of the log. A record
  made from the first is a genuine signature that is not the committed
  row. `lost_statement` proves the general point: a signer can keep the
  policy and enter XMSS for every committed claim while its log holds a
  statement that is not the committed one.

  What does follow is `Opens.placed`, with the three outcomes of the table
  at the top. The third is a fact about the signer's log: an entry at the
  record's address, and another entry for the same index that the row
  records. It does not say how the reader came to hold its record. The
  publisher's replies carry only bytes stored in committed rows
  ([`published_only_after_commit`](PUBLISHER.md)). The model does not tie
  those bytes to the row's own signing call, and a second signature on a
  logged input is no forgery here.

  A later record that this reader accepts on top of it, linked or bridged,
  settles the claim: the claim at this index is then the ledger's, unless
  an accepted record holds a forgery or a step frame collides. A later
  record that only verifies can end in a conflict and settles nothing.
- **Delivery, another reader's coverage or global consistency.**
- **Unique signature bytes.** Equal records at one address need the
  separate [strong unforgeability hypothesis](README.md#conditions-and-open-ends).

## Proved, assumed, estimated

**Proved in Lean, with the audit's three standard axioms.** Every theorem
named above, as the conditional statement it is: for any XMSS (`keyOf`,
`xverify` and `chainOk` are parameters), any hash with 64-byte output and
any slot width that fits U32. The proofs are plain logic about byte
strings. They hold however the accepted records were produced. The
operational readings in this note are not all theorems.

**The verifier on real bytes.** [`Backs`](lean/Cylor/Accepted.lean) says the
history verifier accepts a decoded signature only if `verifyFrom` accepts
the records read from it. `reader_pinned` assumes it.
[`History.verifier_backs`](lean/Cylor/Packages.lean) proves it for the
verifier that calls `Crypto.V3.verify` on the package's signature bytes,
under the key bytes of an honest signer. `History.pinned` then gives a
`Pinned` reader, the one that the [native reader](HISTORY.md) runs.

**Unproved cryptographic hypotheses.**

1. A bound on fresh-message forgery for [one XMSS block](REDUCTION.md#three-single-root-or-single-key-games)
   under the shared SHA-512, for the adversary class in question.
2. No collision among SHA3-512 step and document frames.
3. [Seed replacement](#seed-replacement-across-exposed-key-blocks) for the
   keys derived from every master seed in play.

**Operational assumptions.**

- One serialized signing authority with rollback-protected storage, as in the
  [backend contract](BACKEND.md). It gives the log `H` its one input per
  position. The publisher proof builds that log from the trace of a run.
- A history signature that entered XMSS and was never committed stays
  inside the signer. A record at such an entry's address shows as the
  first outcome of `Placed` while its index stays uncommitted, and as the
  third once another row is committed there.
- The reader resumes from its own latest intact checkpoint and pins the
  right key, application, revision and profile.
- The [deployment assumptions](ASSURANCE.md#what-a-deployment-would-still-have-to-establish)
  include seed quality and custody. Injected digest and storage failures
  give no assurance against side channels or physical faults.

**Estimates.** Every work factor in this folder, including the
[tables](README.md#numbers) and the [search scales](BOUNDS.md#reconcile-the-old-estimator). They describe ideal
hash functions and known attacks. None is a proved bound for Cylor.

## No concrete quantum bound

The [classical and quantum assessment](BOUNDS.md) gives numerical bounds
for two ideal history games. The [ideal signature argument](XMSS-BOUND.md)
bounds the located forgery term when a single public random function
replaces SHA-512. The Lean results identify the events that can explain
a difference. The probability of a difference with the specified hashes
still has no concrete bound.

### The bound that follows

```
Pr[difference]  <=  Pr[violation] + Pr[forgery] + Pr[collision]
```

| Event | In Lean |
|---|---|
| difference | No opening of the reader's final checkpoint with the hashed claims is anchored on the ledger and agrees with it below each verified record |
| violation | `Violation` |
| forgery | `ForgedAmong` |
| collision | `Collides`, for an opening with the hashed claims |

`hashed_or_cause` proves that the first event lies inside the union of
the other three. The inequality is then the union bound. That step is
elementary and is not formalized here.

- It holds for every distribution over runs and for every attacker,
  quantum included. All four events are about classical data: the
  reader's inputs, the signer's log and the ledger.
- It needs the acceptance contract `Pinned` in every run, `H` to be the
  signer's log and the ledger to be canonically framed.
- For the executable publisher the violation term is zero under its
  storage assumption (`published`).
- The forgery and collision terms are hypotheses 1 to 3
  [above](#proved-assumed-estimated). Their values for the concrete
  hashes are unknown.

A record's own claim needs no collision term. For the executable
publisher, the event that no opening with the hashed claims has every
verified record `Placed` lies inside the forgery event alone
(`published_entries`).

### Two chosen openings and one fixed honest opening

The same Lean collision stands for two different games.

| Game | Who chooses | The adversary must supply |
|---|---|---|
| Two chosen openings | One party picks both runs, or picks the documents an honest signer commits | A collision |
| One fixed honest opening | An honest transcript is fixed and revealed before the adversary acts | A second preimage against one of the honest frames |

The [random-function calculation](BOUNDS.md#history-binding-with-a-random-function)
charges for checking the openings and for collisions already present
in the honest transcript. The fixed case requires no prior access or
other information about the remaining oracle. An adversary who picks
documents after querying plays the first game. Neither bound is proved
for SHA3-512.

### Seed replacement across exposed key blocks

The [classical and quantum reduction](REDUCTION.md) gives

```
Pr[ForgedAmong] ≤ joint seed replacement advantage
                  + sum of single-key XMSS forgery bounds over all blocks
```

Use the whole deployment's budgets, including the simulation, in each
term. The joint term can be split into one fixed-salt Extract comparison
and one Expand comparison per root, with all five labels together. The
view includes public seeds, descriptors, every disclosure up to the tail,
randomizers, reader decisions and shared public hash access.

[Reduction.among](lean/Cylor/Reduction.lean) retains an accepted entry
and its decoded signature. It gives a fresh verifying message even after
a sequential signing oracle advances through the target block's skipped
leaves. The probability comparison uses the [block simulation](REDUCTION.md#embedding-a-block-reached-adaptively)
on paper. A concrete number still needs bounds for the primitive games.
