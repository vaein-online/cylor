# What probability can a Cylor reader rely on?

**No nontrivial numerical bound follows for v3 or revision 2 with the specified
hashes**, classically or against a quantum adversary. For either adversary the
Lean proofs locate the events that would explain a bad acceptance. The
[conditional reduction](REDUCTION.md) bounds the located forgery event
in terms of KDF and single-key XMSS games. With one random function
in place of SHA-512, [the ideal-model proof](XMSS-BOUND.md) bounds
the entire located forgery event. History binding uses a separate
random-function assumption for SHA3-512.
Keep the research-only recommendation.

The original analysis assessed
[835951a](baselines/835951a.tar.gz).
From a clean checkout containing the assessment, run

```sh
make -C security bounds-check
make -C security bounds
make -C security lean
```

The first two use Python 3 and its standard library. The second includes
the first and prints the four numerical tables below, the
[reduction tables](REDUCTION.md#two-workloads), the
[ideal signature bounds](XMSS-BOUND.md#two-workloads) and search scenarios.
The last [audits the Lean statements](README.md#check-the-lean-proofs)
and compares the allocator, signer, publisher and reader with the model.
The probability arguments and calculations here are on paper and in Python.

On a clean checkout of the reduction proof and calculator,
`make -C security bounds` passed all 15 tests and reproduced both workload
calculations. `make -C security lean` passed with 661 required theorems,
103 binary fixtures and 2,567 signer inputs. It checked the interrupted
prefix, block and slot transitions, publisher retries and reader replay.

For the ideal-model analysis, both targets passed on a clean checkout of the
proof, calculator and finite comparison (`c76e8f6`).
`make -C security lean` audited 667 required theorems, including four
new WOTS+ results. The 256 record layouts, 103 binary fixtures and
signer, publisher and reader checks passed. `make -C security bounds`
passed all 20 tests and reproduced the four ideal forgery ceilings.

## Which event is bounded?

Fix an honestly generated **full public key**, profile, revision and exact
application bytes. Give the adversary the public key, adaptive classical
access to plain signing outside the reserved contexts and to publication,
public replies, packages, certificates, disclosures and reader decisions.
It can interrupt requests and submit candidate records and bridges. Verification,
signing and outputs are classical. Public hash computations can be classical
or coherent quantum queries. There is no signing oracle in superposition.

Assume fresh independent uniform 64-byte master seeds, one serialized
authority per root, the [storage contract](BACKEND.md), correct deterministic
digests, no secret leakage and intact reader checkpoints. Count the whole
signing log to the end of the experiment, including invocations lost before
delivery. Match the signer's material, full key, profile and domain throughout.
Use [`History.pinned`](lean/Cylor/Packages.lean) for a decoded honest key, a
canonically framed ledger, fitting fields and indices below 2^384.
The inclusions apply pointwise, even for a particular pinned key. An
average over key generation would not establish a worst-case guarantee
for every deployed key. The abstract [`Pinned` contract](ACCEPTED.md#what-is-pinned) alone does
not enforce all these deployment choices.

For any finite run, bound the numbers of signatures and exposed keys as below.
Let `q₂` and `q₃` count public SHA-512 and SHA3-512 evaluations respectively,
including preprocessing, across the experiment. Charge one full input per
query, including any performed to simulate the transcript or check candidate
outputs. Keep signing calls separate. An evaluation of an arbitrarily long
input costs one query in this model. This is no bound on compression calls,
time, circuit depth or memory. The history examples use 2^128 queries
including their checks. The [signature examples](XMSS-BOUND.md#two-workloads)
allow 2^128 outside queries to each hash and then add simulation and
challenger costs. F is unknown for the concrete hashes in either case.

| Failure event | Classical and quantum conclusion | First missing step |
| --- | --- | --- |
| A. Offline acceptance at an address without an XMSS entry there for the exact context and document | `Pr[A] ≤ Pr[F]` | Bound fixed-salt Extract, joint Expand and one-key XMSS for shared SHA-512 |
| B. No opening with the reader's actual hashed claims is anchored and agrees with the ledger **below** every accepted record | `Pr[B] ≤ Pr[V] + Pr[F] + Pr[C]` | Quantify F and framed SHA3-512 collisions, and justify policy if using another signer |
| Two chosen openings differ over one interval with the same final commitment | At most the chance of a step collision, plus a document collision if comparing disclosed documents | Justify the random-function model or supply a concrete SHA3-512 bound |
| Adversary supplies an alternative to one fixed honest opening | At most the chance of a second preimage against the honest frames | As above, with a fixed transcript and fresh remaining oracle |
| Newest claim committed | No such implication even for a genuine signature | Need evidence of commit or a later accepted extension |
| Skipped signature verified | No such implication even with binding | Need the signature and its check |

### From acceptance to events

- **F** is [`ForgedIn`](lean/Cylor/Unforgeable.lean) for A, or
  [`ForgedAmong`](lean/Cylor/Accepted.lean) over the reader's accepted records
  for B. One of their own XMSS records verifies under a block key of an
  opened slot, at leaf `i mod s` in block `i div s`, on verifier-computed
  input never signed at **any** position in that slot. Include parent
  certificates. The bare existence predicate `XmssForgery` would not
  locate a record supplied by the adversary.
- [`V3.verify_authentic`](lean/Cylor/Verify.lean) gives the exact call or F.
  [`prior_commit`, `profile_once`](lean/Cylor/Traces.lean) and
  [`physical_once`](lean/Cylor/SigningInputs.lean) connect invocation to
  reservation and single use. A reservation alone can be empty. The same
  document signed elsewhere does not defeat freshness at this address.
  [`record_entered`](lean/Cylor/Accepted.lean) and
  [`context_inj`](lean/Cylor/Policy.lean) specialize the statement to the
  application, logical index and signed predecessor. Neither a root identifier
  collision term nor a disclosure inversion term is needed for A.
- **V** is [`Violation`](lean/Cylor/Policy.lean), an entry past the next
  logical index or over the wrong ledger prefix. **C** is `Collides` for
  an opening with the hashed claims, between unequal reader and ledger step
  inputs with equal outputs. [`hashed_or_cause`](lean/Cylor/Accepted.lean)
  gives the inclusion for B. `Anchored` compares signed predecessors,
  `Agrees` compares address/digest pairs from the reader's start up to each
  signed index, excluding that index. The union bound requires no independence.
  Only for a signer satisfying the policy may V be dropped. For the executable
  publisher this follows from [`on_chain`](lean/Cylor/PublisherTrace.lean)
  and `published` under the operational assumptions.
- [`published_entries`, `Opens.placed`, `Opens.covered`](lean/Cylor/Accepted.lean)
  distinguish signing, commitment and coverage. A lost signing can precede a
  committed retry at a fresh address for the same index. A later record
  **accepted on top** settles the earlier claim subject to B. With the
  publisher, agreed skipped claims identify log entries. A bridge still
  checks no skipped signature. Adoption supplies no earlier opening.
  [`lost_statement` and `unsigned_claim`](lean/Cylor/Policy.lean)
  explain why stronger conclusions fail.

## Workload and key counts

Use [the two planning examples](DEFAULTS.md#size-the-root). Each has one
root, 365 days per year and ten years of new demand at 100 or 300,000 per
day. For a reproducible schedule, put every new call in one history, retry
each committed row once, spend the entire rounded-up 25% margin on bottom
interruptions, and lose one root child before activation. Charge all losses
**after invocation**. These are workload choices. Exact committed retries
can involve hashing but add no reservation or signing call
([`restart_exact`](lean/Cylor/Publication.lean)). A plain re-signing or
retry before commit spends fresh capacity.

| Profile | Roots | New | Retries | Burns | Subtree loss | Positions |
| --- | --- | --- | --- | --- | --- | --- |
| 0x11 | 1 | 365,000 | 365,000 | 91,250 | 1,024 | 457,274 |
| 0x22 | 1 | 1,095,000,000 | 1,095,000,000 | 273,750,000 | 4,194,304 | 1,372,944,304 |

Let `U = new + burns`, `d` be depth, `b` width, `s` leaves per block and
`g = ceil(b/s)`. Here `s = 1024`, with `(d,b,g) = (2,1024,1)` or
`(3,2048,2)`. Lost capacity is `b^(d−1)`. Pack the other reservations
consecutively. The root has one descriptor. At level `j = 1 … d−1`
there are `ceil(U / b^(d−j))` descriptors, plus one at level 1 for the
lost child. It has no descendants. Counting the lost interval as bottom
calls would invent child keys on 0x22.

| Profile | Slots by level | Certificates | XMSS calls | All keys | Used keys | Expansions |
| --- | --- | --- | --- | --- | --- | --- |
| 0x11 | 1 / 447 | 447 | 456,697 | 448 | 447 | 1,793 |
| 0x22 | 1 / 328 / 668,335 | 668,663 | 1,369,418,663 | 1,337,328 | 1,337,324 | 4,680,649 |

For `R` roots with this schedule, sum level counts across roots to get
`S` descriptors. Each non-root descriptor costs one parent call. Reusing
stored certificates is free of new calls. Total XMSS calls are
`R U + S − R`. Charge **all** `K = g S` block keys, including the lost
child and untouched blocks of partially used slots. This is an upper bound
on exposure, even if some bytes stay private. The *used* column counts
blocks reached by calls. For each root and level round its calls up in
units of `min(s,b)` since blocks align with slots. A key signs at most
that many times by [packing](lean/Cylor/Packing.lean) and single use.
There are at most `R + S + 3K` distinct root/input pairs for HKDF expansion
with on-demand generation. Rebuilding a cache repeats the same inputs.

[The counter](model/exposure.py) handles multiple identical roots. For
different workloads add counts across roots, keeping histories separate.
A union over root events is valid even with shared hashes if each term
already allows the full joint view. The [block simulation](REDUCTION.md#embedding-a-block-reached-adaptively)
provides that view in each single-key game. Extra child losses, abandonment
or speculative derivations beyond this schedule need their own accounting.

## History binding with a random function

Fix the same domain, start index, length, well-formed frames and final
commitment in both openings. [`history_binding`](lean/Cylor/History.lean)
gives equal origin and claims or two unequal step frames with equal hashes.
[`Opens.unique`](lean/Cylor/Accepted.lean) gives this for one represented
checkpoint. Equal origins and claims reconstruct identical contexts. At a
commonly opened index a different document with the same digest then
gives a document collision by `document_binding`. A skip need supply only
an address and digest. There is no assertion of document availability.

Replace SHA3-512 by **one** uniform random function on a finite input domain
large enough for the run, range size `N = 2^512`. Count queries to it,
including replay to locate the colliding pair, failed checks and guesses
evaluated by the verifier. Assume no uncharged oracle-dependent advice.
Cap each expression at one. The table uses `q = 2^128`, rounded **up**
to powers of two. Each row covers both step and document frames together.

| Opening | Honest frames | Classical | Quantum |
| --- | --- | --- | --- |
| Two chosen | — | 2^-257 | 2^-119 |
| Fixed 0x11 | 730,000 | 2^-364 | 2^-231 |
| Fixed 0x22 | 2,190,000,000 | 2^-352 | 2^-219 |

**Two chosen.** Permit adaptive choice of both openings, including
documents selected by the requester. Charge the whole transcript to `q`.
The classical ceiling is `choose(q,2)/N` since each fresh answer is uniform
against the preceding answers. For quantum queries use
[Chung et al., Theorem 5.29](https://arxiv.org/pdf/2010.11658#page=21)
with parallelism 1 and `M = N`. Its ceiling is
`(2e(q+1)√(10(q+1)) + √2)²/N ≤ 400(q+1)³/N`.
The looser integer constant avoids floating point rounding.
[Zhandry, Theorems 2.2 and 3.1](https://arxiv.org/pdf/1312.1027#page=4)
gives the order of growth for unrestricted collisions in a sufficiently
large domain. The often quoted 2^171 query scale does not establish that a
collision supplies valid openings or a signature.

**Fixed honest.** Generate one honest classical opening before adversarial
access. Reveal its full step and document transcript of at most `T`
distinct inputs. Here `T = 2 × new` for the committed rows. Repeat lookups
change no values. Condition on independent information from disjoint
labels such as genesis. Exclude preprocessing, target selection by the
adversary and any additional information about the remaining oracle.
The post-reveal budget `q` includes checking the alternative opening.
An independently chosen digest with no supplied opening is a different game.

1. Pay `choose(T,2)/N` for any collision already among honest evaluations.
   This classical bound holds for adaptively constructed frames by conditioning
   on preceding answers. Outside this event an alternative must hit an honest
   output at a **fresh** input.
2. Conditional on the transcript the remaining answers are independent and
   uniform. Mark inputs whose answers belong to the revealed output set.
   Marks are independent with probability `λ ≤ T/N`. By
   [Drake et al., Lemma 11](https://opencryptology.org/2025/055.pdf#page=45),
   finding a marked input in `r` predicate queries has probability at most
   `λ(r+1)` classically or `8λ(r+1)²` with quantum access.
3. To simulate a full function query, preselect independent uniform values
   inside and outside the target set at each fresh input. Use the mark to
   return the corresponding value, coherently uncomputing the mark for a
   quantum query. Answer known inputs from the transcript. This costs at most
   one classical or two quantum predicate queries per call. Thus add
   `T(q+1)/N` or `8T(2q+1)²/N` respectively. The case `T ≥ N` is trivial.

Both arguments first lose applicability to the actual scheme at the
random-function substitution. [FIPS 202 §6.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=28)
defines SHA3-512 with a fixed Keccak permutation. Framing separates inputs
and gives no random-oracle equivalence. In particular, a live adaptive ledger
cannot automatically use the smaller fixed-opening figures.

## What is missing between one XMSS key and a root

The [conditional reduction](REDUCTION.md) applies to both classes. For either class of adversary the
chance of F is at most the sum of a joint seed distinguishing advantage
and one chosen-message forgery probability per block key, capped at one.
Each term allows the full adversary and the [simulation costs](REDUCTION.md#inequalities-and-budgets).
For the workloads above the sum is

```
0x11    Extract + Expand(1,793)     +       448 XMSS(10,1024)
0x22    Extract + Expand(4,680,649) + 1,337,328 XMSS(10,1024)
```

[Lean](lean/Cylor/Reduction.lean) now checks the sequential leaf and
fresh-message argument. The simulator advances across gaps by privately
querying the empty string. It can never equal a v3 frame. Exact retries
of committed packages take no signing queries. The probability comparison
and preservation of the joint view are arguments on paper.

The first missing number for the specified hashes is already the advantage
for distinguishing fixed-salt Extract from uniform. Joint Expand under a
uniform key and one-key XMSS also need bounds with the same public SHA-512
available throughout.

### With a single ideal function for SHA-512

The [single-key argument](XMSS-BOUND.md) uses the same ideal model as the
[seed replacement bound](REDUCTION.md#optional-bound-for-a-single-public-random-function).
The challenger records its own hash inputs and outputs. Outside a
collision in that log, every successful fresh-message forgery supplies
a hidden earlier WOTS+ chain value. The proof bounds the chance of
predicting it with classical or coherent access to the same function
used for all SHA-512 operations.

At 2^128 outside queries to each hash, plus [simulation and challenger
costs](XMSS-BOUND.md#two-workloads), the ceilings for F are 2^-248
classically and 2^-110 with quantum queries on `0x11`. On `0x22` they
are 2^-236 and 2^-99. These apply to the interrupted workloads above
with their stated caps. They also bound A in that model. For B they
bound only its forgery term. The collision and policy terms still
need their own treatment with compatible assumptions and budgets.

### What the one-key sources give

Write `N = 2^512`, `n = 64` bytes, `w = 16`, `len = 131`,
`L = 2^h = 1024` leaves for the two workloads
([RFC 8391 §5.3](https://www.rfc-editor.org/rfc/rfc8391#section-5.3)).
The following are statements about the **source games**.

- [Barbosa et al., Security Theorems 1–3](https://opencryptology.org/2023/408/versions/20260428T172000Z.pdf#page=18)
  give a classical reduction. Theorem 1 for `L` randomized WOTS keys
  charges `(w−2) UD + TCR + PRE` for the chain function. The target
  counts are `L len` for UD and PRE and `L len w` for TCR. These are
  undetectability, target collision and preimage games with distinct tweaks
  in a collection. Theorem 2 for fixed-length random-message security adds
  the secret expansion PRF and public-key compression and tree TCR terms
  with `L` and `L−1` targets respectively.
- Theorem 3 for chosen messages assumes random-oracle message compression.
  It adds the randomizer PRF and multi-target extended target collision
  advantage, plus `(q_M + q_S + 1) q_S / |MS| + L/N`. Here `q_M` counts
  message-oracle queries, `q_S ≤ L` signature requests and the indexing
  seed space has size `|MS| = N` in the 64-byte comparison.
  [The RFC refinement, §§5.1–5.2](https://opencryptology.org/2026/134.pdf#page=14)
  needs in-range signature indices (v3 checks the exact leaf) and **joint**
  assumptions for the chain, randomized node and entire L-tree operations.
  No numerical instantiation of those assumptions for shared SHA-512
  follows. The classical reduction also leaves the quantum game change open.

## Reconcile the old estimator

[The script](model/bounds.py) retains the old arithmetic for comparison.
Use `q` as the same hypothetical quantum query count in every term, and
`u = min(s,b)` signing queries even for an unused block. This convention
has no proved conversion from the real `q₂, q₃` budget. The sum is
`X + K(14 UD + PRE + 3 TCR + 2 X + MSG)`.

| Component | Arithmetic | Source and missing hypothesis |
| --- | --- | --- |
| UD | `12q/√N` | [Drake et al., Theorem 4](https://opencryptology.org/2025/055.pdf#page=46) |
| PRE | `8(q+1)²/N + 12(q+1)/√N` | [Theorem 7](https://opencryptology.org/2025/055.pdf#page=52) |
| TCR | `32(q+1)²/N + 32q²/N` | [Lemma 18](https://opencryptology.org/2025/055.pdf#page=50) |
| X | `8(q+1)²/N` | Assumed placeholder, once for HKDF and twice per block for the PRFs. No theorem supplies this substitution. |
| MSG | `8a(u+q)²/N + 1.5u√((q+u)/N)` | [Grilo et al., Proposition 1 and §3.2](https://arxiv.org/pdf/2010.15103#page=12), with `q_H=q`, `q_s=u`, uniform salt space and digest range both of size N |

The first three rows require a tweakable **random oracle**, `q` quantum
queries, classical targets with distinct tweaks and a random public
parameter revealed after the challenge phase (Definitions 3–5). Substitute
range size and public parameter space size N and, for UD and PRE, a uniform
input subspace of size N. Using these games separately for the collection
in Theorems 1–2 is unproved. In particular the TCR parameter-space term
is distinct from the range term even though the numbers coincide here.

The old MSG uses `a = u` from the generic hash-and-sign comparison on
page 11. The final indexed target-collision display on page 12 uses
`a = 1` with a distinct index and fresh uniform randomizer for each
classical request in the quantum random-oracle model. Apply that change
alone in the indexed columns. The real randomizer is deterministic.
Neither display by itself replaces the entire classical Theorem 3,
including its extra bad events, in a quantum proof.

| Case | Keys | Per key | Old 1 | Indexed 1 | Old 2^-30 | Indexed 2^-30 |
| --- | --- | --- | --- | --- | --- | --- |
| Single block | 1 | 1024 | 248.23 | 248.50 | 218.51 | 218.51 |
| 0x11 | 448 | 1024 | 239.70 | 239.70 | 209.70 | 209.70 |
| 0x22 | 1,337,328 | 1024 | 228.16 | 228.16 | 198.16 | 198.16 |
| 0x22 2^20 | 1,028 | 1024 | 238.50 | 238.50 | 208.50 | 208.50 |
| 0x22 2^33 | 8,392,706 | 1024 | 225.51 | 225.51 | 195.51 | 195.51 |
| 0xff 2^64 | 17,592,187,093,216 | 1048576 | 204.51 | 204.51 | 174.51 | 174.51 |

Each entry in the last four columns is **log₂ queries** where the assumed
sum reaches the stated value. The last three rows reproduce the earlier
uninterrupted examples. Even the single-block row retains one HKDF
placeholder. Changing MSG moves its first crossing by about 0.27. For many
keys the linear contribution near the crossing is about `180 K q/√N`, so
the two choices agree to the displayed precision for both workloads.
The 2^-30 columns use a probability target of about one in a billion.
Reaching one makes even a valid upper bound trivial. None of these crossings
is a threshold for successful forgery.

**Search costs** answer a separate question. The [generic scenarios](README.md#numbers)
count log₂ classical hash trials or Grover iterations, each potentially
requiring multiple queries. The 512 / 256 single-target scales assume
unstructured search. The 448 / 224 example presumes 2^64 usable pooled
targets and substantial quantum memory. Seeing that many signatures does
not establish pooling. Long-message, many-root and position-reuse scenarios
likewise give no upper bound on an adversary's success. Reuse violates the
reservation premise.

Independent assessment
can review these assumptions. A quantitative signature claim would need
numerical KDF and per-key bounds under the access rules above. Any numerical
history claim additionally needs a justified SHA3-512 model for the
relevant transcript.
