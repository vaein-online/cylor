# From a located v3 forgery to one XMSS key

The reduction study studies the v3 and
revision 2 rules at `e497019`.
The result is a **conditional reduction** for classical and quantum adversaries.
For one root, pay once for replacing the derived values together and once
per block key for a single-key chosen-message forgery. Each comparison
allows the cost of simulating the entire deployment. The probabilities
for the specified SHA-512 remain unknown.

[Lean](lean/Cylor/Reduction.lean) checks the deterministic part through
leaf placement and fresh-message extraction. The experiments, simulations
and probability arguments below are proofs on paper. The [calculation](#two-workloads)
counts queries and coefficients. A [separate proof](XMSS-BOUND.md)
instantiates the single-key game in the same ideal model as the KDF.

## Real experiment and event F

1. Fix a finite list of roots, their profiles, application namespaces and
   the budgets below. For each root generate an independent uniform **64-byte
   master**. Run [v3 §4](../docs/cylor-xmss-spec.md#4-key-generation-and-disclosures).
   Give out the keys and pin each complete byte string
   `cfg || instance || desc([])` to its root. Keep an explicit root handle
   even if two keys or identifiers coincide. The reader checks against
   its pin. The probability averages over generation, adversary coins and
   measurements. It gives no worst-case guarantee conditional on particular
   public bytes.
2. Run the [serialized authority](lean/Cylor/Publisher.lean) for each root
   and [pinned readers](ACCEPTED.md#what-is-pinned) with intact checkpoints.
   Allow adaptive interleaving across roots, plain signing outside reserved
   contexts, publication, stored retries, certificate resends, interruptions,
   recovery, verification and reader submissions including bridges. Give the
   adversary all public results, including refusals, packages, skips, addresses,
   disclosures and reader decisions. Allow the interruption schedule to
   select any legal storage outcome. Keep the [store assumptions](BACKEND.md),
   including fencing and atomicity. Digests answer correctly. There is no
   seed export, partial computation leakage, timing channel or observation
   of private oracle calls. Interrupted invocations can be completed privately
   and their answers discarded.
3. Use **one** public function H for SHA-512 throughout HMAC, XMSS secret
   expansion, key and mask generation, chains, both kinds of tree, message
   randomization and compression. Use one G for SHA3-512 throughout root,
   disclosure and history computations. All parties have the same functions
   in every game. Charge the adversary at most `a₂, a₃` public full-input
   queries, including preprocessing before key delivery. Class C uses classical
   queries. Class Q can query either function coherently by XOR into an output
   register, including between requests. All other interfaces, including
   adversarial commands, candidates, responses and final output, are classical
   in both classes. No coherent signing or derivation service is available.
   For public algorithms, include any local implementations in the time or
   circuit budget. Query counting alone has no computational force for a fixed
   publicly computable hash.
4. Collect offline candidates (root, context, document, signature) and accepted
   history entries, including any designated final outputs. Use fitting fields,
   the wire checks and history indices below 2^384. Reject malformed candidates.
   Close the logs at the end, including every invocation even when its result
   was lost. For each root use `Signing.honest` for its material and complete
   trace, and the concrete [`V3.scheme`](lean/Cylor/Verify.lean). **F** means
   that at least one accepted candidate satisfies [`ForgedIn`](lean/Cylor/Unforgeable.lean)
   or an accepted history list satisfies [`ForgedAmong`](lean/Cylor/Accepted.lean)
   with the corresponding records and history context.

Here is a finite test for F. Decode each accepted signature and enumerate its
levels, including the final message. At a path P with digit i, reconstruct
the `Level` input x from the candidate and the pinned root identifier.
For history use the entry's application, index, signed predecessor and document.
Require an opened P (root, then recursively a logged certification of its
honest descriptor), `i < b`, and verification at leaf `i mod s` under block
`i div s` of the **honest** descriptor of P. A deeper candidate descriptor
may have diverged from that descriptor. Compare x against all logged inputs
at P. Report a witness exactly when none equals x. The log determines
`Opened` by following child calls from the root. The child and message
labels are disjoint and the logged child input contains the child's descriptor.
See [`Signing.log`](lean/Cylor/SigningInputs.lean) and
[`unqueried_iff`](lean/Cylor/TraceAuthentication.lean). No search for
signatures outside the supplied records is involved.

By [`V3.verify_authentic`](lean/Cylor/Verify.lean), acceptance without a
call at the returned address on the exact context and document implies F.
For history, substitute the bound on F in [the disagreement inequality](BOUNDS.md#from-acceptance-to-events).
The policy and SHA3-512 collision terms remain separate. This gives no new
guarantee of commitment for the newest record or verification of skips.

## Three single-root or single-key games

Every game grants the same public H and G access as the real experiment,
with the **enlarged** budgets below. A distinguishing advantage is an
absolute difference of probabilities of output 1. Use separate upper
bounds on the supremum over the permitted algorithms for each class
`a ∈ {C,Q}`. The following definitions also apply if the functions are
sampled once at the start of a game.

* **Extract, Dₐ.** Give the distinguisher either
  `HMAC_H("cylor-slot-v3", master)` or an independent uniform 64-byte
  string. The literal public salt is the key, the hidden uniform master
  is the data. Even the PRK itself is given to this distinguisher.
* **Expand, Pₐ(E).** With one hidden uniform 64-byte key k, answer at most
  E distinct adaptive classical messages m by `HMAC_H(k,m)`, or by one
  independent uniform random function to 64-byte strings. Cache repeats.
  The required domain consists of all legal `info || 0x01` for the profile.
  This is the one-block case of [RFC 5869 §§2.2–2.3](https://www.rfc-editor.org/rfc/rfc5869#section-2.2).
* **XMSS, Xₐ(h,u).** Generate one key from three independent uniform
  64-byte strings `SK_SEED, SK_PRF, PUB_SEED`. Give the canonical
  `OID || root || PUB_SEED` for height h. Use the [v3 implementation](lean/Cylor/Xmss.lean)
  of XMSS-SHA2_h_512, including prefix 4 for secret starts, the shared
  keyed and masked node operation, and the deterministic randomizer
  derived from `SK_PRF` and the leaf. The oracle signs up to u arbitrary
  classical byte strings, including empty and repeated messages, on leaves
  0, 1, … in order, advancing on every call. See
  [RFC 8391, Algorithms 12–14](https://www.rfc-editor.org/rfc/rfc8391#section-4.1.9).
  Bound success in outputting **one** verifying message and signature with
  an in-range index, on a message never queried. It may use a previously
  queried leaf. Aborting loses. This is ordinary message freshness, as in
  [Barbosa et al., Fig. 15](https://opencryptology.org/2023/408/versions/20260428T172000Z.pdf#page=29).
  The [one-key literature](BOUNDS.md#what-the-one-key-sources-give) does
  not instantiate X for this shared H.

## Joint seed replacement

Let Jₐ be the supremum distinguishing advantage for a classical derivation
interface indexed by (root handle r, m), with at most Eᵣ distinct messages
per root. In the real arm use a fresh master per root, Extract, then Expand.
In the other arm sample independent uniform entries on first use, one
consistent table per root. Neither arm exports the master or PRK. The
distinguisher can see the raw derived values. Its public hash access can
be quantum in class Q.

Run the full experiment using that interface and output the test for F.
For each root form `info = F(label, cfg, path(P), extra)` as in
[`Seeds.lean`](lean/Cylor/Seeds.lean), with F here the v3 frame. The
`instance` uses the empty path, each `tail` uses its own path, both with
empty extra. Each of `xmss-sk`, `xmss-prf`, `xmss-pub` uses the slot path
and four-byte block number. [`kdfInfo_inj`](lean/Cylor/Derivation.lean)
and `blockInfo_inj` separate these encodable inputs. Appending one common
byte preserves separation. Rebuilds use the same entries. Thus the ideal
arm gives independent seed triples across all block coordinates, independent
also of instance and tail values. Equal sampled values are possible.

Compute all downstream data in both arms. Hash each tail backwards b times
with G to get the endpoint. Disclose element `i+1`, including the tail at
`b−1`. Construct descriptors with every public seed and tree root, hash the
full key to form the identifier, and use the actual signatures with their
message randomizers. Compute all history frames, commitments and reader
checks with G. This postprocessing includes the full public transcript
and every direct public hash query. Consequently

```
Prₐ[F real] ≤ Prₐ[F independent] + Jₐ.
```

To bound the difference, first replace one extracted PRK at a time.
For root r take the Extract challenge as its PRK and do every expansion
locally. Its master is used nowhere else. Generate earlier uniform PRKs
and later real ones locally. The two arms give adjacent games exactly.
Then replace one root's entire Expand function at a time. Answer its
requests through the Expand challenge, the earlier roots from independent
tables and the later roots by HMAC with independently sampled uniform keys.
The challenge key need never be known. The same public H handles all local
computations, even when a master, PRK or HMAC input happens to repeat across
roots. There is no conditioning on absence of collisions. By telescoping,
the cost is at most `Σᵣ (Dₐ + Pₐ(Eᵣ))`. This argument works for any joint
distinguisher when the single-root games allow the additional work of
answering its other roots. For the test above the budgets below cover
the composed simulations directly.

## Embedding a block reached adaptively

In the independent game let Kᵣ bound all blocks generated at root r.
Order the descriptors by first need, starting with the root, then on the
corresponding parent invocation. Within each descriptor assign all blocks
in index order **before** observing their values. This includes unused
blocks and children whose activation never finishes. Private speculative
work can be deferred in this experiment. If its results become observable,
count and assign those blocks at first use as well.

For each r and each ordinal j from 1 through Kᵣ construct one XMSS adversary.

1. Hold its challenge public key privately until that ordinal is needed.
   At that point install it in the descriptor. Generate all other triples
   and all independent instance and tail values locally. Cache the descriptor.
   If never reached, lose. For fixed H and G the unused triple at that ordinal
   would be independent of the past, and the challenge has precisely its
   distribution, including the public seed. The simulator never uses the
   target's private values except through its signing oracle. The ideal
   derivation table is internal to this experiment.
2. Run the allocator and publisher, including stale-owner checks, burns,
   interrupted writes and recovery. At every invocation log the actual
   [prepared input](lean/Cylor/SigningInputs.lean). For a parent, build the
   child descriptor first and sign the child frame at the parent's position.
   For a bottom call sign the message frame with the exact context and
   document. Publication uses the current logical index and predecessor.
   Compute the digest, step and stored package under the same rules.
   Preserve cached certificates, archives and reader state. A committed
   retry checks the stored digest using the original predecessor and
   returns the original package on a match, including the original signature.
   Return conflict on mismatch. A retry before commitment may spend a new
   position.
3. Sign locally by leaf for other blocks. For the target keep a sequential
   cursor n, initially zero. For a call at leaf k ask for the empty byte
   string `k−n` times, discard the replies, ask for the real input and set
   `n := k+1`. Never pad at the end. Loss **before** invocation adds no
   request and may leave a gap. Loss **after** invocation consumes the
   real call even when no signature is returned. An abandoned subtree may
   simply never be reached again.
4. Finish the adversary's run, then find the first F witness in a fixed
   order of roots, records and levels. If it belongs to the designated
   ordinal, output its x and signature. Otherwise lose.

**Why the transcript is exact.** [`requests_ordered`](lean/Cylor/Reduction.lean)
projects the allocator's strict order to one slot and block for the whole
trace, including certificates. `queries_spec` places each real input at
its own leaf and bounds the number of calls by `u = min(b,s)`, even when
the block has fewer usable positions than leaves. Requests for each prefix
are a prefix of the final sequence because padding occurs only immediately
before a real call. The deterministic signature at a leaf depends on its key,
index and input. Earlier fillers affect only the cursor. They cannot change
the public functions or any other block. Given the same keys and functions,
induction over public interactions therefore gives identical replies and
state transitions. For a quantum adversary the public oracle transformations
are identical too. Keep the adversary's private registers untouched, forward
queries and use the same classical response channels. This gives the same
joint state at every step, with no rewinding or inspection of quantum queries.

**Why the output wins.** By `opened_slot`, the path of an F witness is
the root or has a logged parent invocation. Therefore it has a block ordinal.
For a generated descriptor, [`desc_block`](lean/Cylor/SigningInputs.lean)
puts the canonical key at offset `64 + 132 * block`. The descriptor codec
reads that block and `scheme.keyOf` re-encodes it, so this is exactly the
embedded key when selected. `located` and `among` retain the record and its
verification under this key. `accepted` specializes the implication to
offline bytes missing the exact call. By `level_fresh`, no real query
matches x since none in the entire slot did, and no filler matches either.
Both child and message frames are nonempty even for an empty document.
This proves freshness against **all** target oracle queries.

## Inequalities and budgets

Partition F in the independent game by the chosen witness's root and
ordinal. Each part has probability at most the success of the corresponding
single-key adversary. Sum the parts and apply joint replacement. With all
right sides capped at one, for a common profile this gives

```
Pr_C[F real] ≤ J_C + K X_C(h,u) ≤ R D_C + Σᵣ P_C(Eᵣ) + K X_C(h,u)
Pr_Q[F real] ≤ J_Q + K X_Q(h,u) ≤ R D_Q + Σᵣ P_Q(Eᵣ) + K X_Q(h,u)
```

Here use the hybrid bound for J with the simulation allowance just described.
For mixed profiles use `Σᵣ Kᵣ Xₐ(hᵣ,uᵣ)` and each root's own Expand domain.
No independence of success events is needed. There is no extra factor for
choosing an output, signature level or leaf. Each reduction runs the entire
adversary once, with its full budget.

Set deterministic caps in advance and enforce them in every game. Count all
roots together unless subscripted. Write R for roots, S for descriptors,
`K = g S` for blocks, `E = R + S + 3K` for expansions, Cₛ for actual XMSS
invocations including parent calls, V for all complete v3 verification
attempts including internal checks and final candidates, L for signature
records scanned for F, and Y for other G calls including history work.
Use `Q₂ = a₂ + extra₂` and `Q₃ = a₃ + extra₃` as public query allowances
in each single-root or single-key comparison (the total budgets called q₂
and q₃ in the [assessment](BOUNDS.md#which-event-is-bounded)). For J limit
the distinguisher itself to `Q₂ − 2 (R+E)` and Q₃, reserving the balance
and the corresponding time and space for the hybrids to implement all
local KDF calls. The F test fits because it obtains every derivation from
the joint interface. A cap violation aborts
before excess work. For an uncapped application add its real overflow
probability or prove the caps. An observed or expected key count alone
does not justify a multiplier.

For a common profile, cache every tree, chain and derived value. The following
conservative counts include room even for challenger setup and verification.
Each H or G evaluation is one full-message query.

```
s = 2^h, w = 16, len = 131, c = 3 len (w−1)
Build  = s (len + c + 4 (len−1)) + 4 (s−1)
Sign   = 2 + len + c
Verify = 1 + c + 4 (len−1 + h)
extra₂ = 2 (R+E) + K Build + (Cₛ+u) Sign + (d (V+L)+1) Verify
extra₃ = b S + R + (d b+1) V + Y
```

Each chain start costs one H, each step two public PRFs and one F operation.
Each binary node costs three PRFs and one hash. The L-tree has `len−1`
such nodes. Signing adds a randomizer and message hash and reads cached
siblings. Verification adds a message hash and h path nodes. Each HMAC
costs two H calls. Only one target needs padding. Allow a second verification
of each candidate level against the honest key and one final XMSS check.
G forms b links per slot and one identifier per root, then at most one
identifier and d full walks per verification. For mixed profiles sum local
costs with their own dimensions, allowing one padding and final-check
allowance at the maximum dimensions.

Also fix time, workspace, command, byte and maximum input-length caps.
Allow the adversary's full time and space plus the above evaluations at
their actual lengths, key generation, random sampling, classical protocol
execution, logging, decoding and witness selection. For example, store
`O(K s + S b + E)` digests and the full transcript including framed inputs
and stored packages. With B bytes bounding each object (including a slot
path and framed input), the additional witness scan can compare each of
d L levels to all Cₛ entries in `O(d L (Cₛ+1) B)` byte work, plus the
listed hashes, by recording opened paths as calls occur. Include any
dictionary, storage and circuit costs in the allowed resources. These
counts alone give no running time bound for unrestricted document lengths.

## Optional bound for a single public random function

In **this section only**, replace H everywhere by one uniformly random
function on the bounded input domain, consistent across all lengths and
uses. Grant access only by queries. Allow no advice correlated with the
table. G can be fixed or sampled independently. Put `N = 2^512`.
The following elementary query argument bounds the two KDF terms. It
does not replace XMSS with an ideal signature oracle.

Write I(k) and O(k) for the 128-byte zero-padded key XORed with the inner
and outer pads of [RFC 2104 §2](https://www.rfc-editor.org/rfc/rfc2104#section-2).
Our keys fit without hashing. HMAC on m is
`H(O(k) || H(I(k) || m))`.

**Extract.** Sample independent uniform 64-byte strings M, U and V and
give out V. Compare an independent table H to the same table changed at

```
I(salt) || M  ↦ U
O(salt) || U  ↦ V
```

The prefixes are disjoint. For fixed M these assignments sample a uniform
inner answer and then a uniform answer at a distinct outer point, exactly
as in real extraction. With the unchanged table V is independent of H.
Even given V, each fixed query in the unchanged run lies in the changed
set with probability at most `1/N`, since M and U are hidden and independent
of that run.

**Expand.** Sample k uniformly and independently choose random functions
A on expansion messages and B on 64-byte values, both with 64-byte outputs.
Answer classical requests by `B(A(m))` in both runs. Compare an independent
H to H changed on the slices

```
I(k) || m  ↦ A(m)     for every legal m
O(k) || z  ↦ B(z)     for every 64-byte z
```

For fixed k the changed table is uniform and implements the real HMAC
challenge. In the unchanged run the entire interaction is independent
of k. A fixed public query can match at most one k across both slices.
The padded key's final byte is zero before applying the two different
pads, and either prefix determines k. Again the probability is at most
`1/N`. This includes queries made through local XMSS or other-root
computations.

**Cost of changing the table.** Classically the two runs agree up to a
first hit, so charge `Q₂/N` for each comparison. For the quantum case
use a query hybrid (for background see [Bennett et al. §3](https://arxiv.org/pdf/quant-ph/9701001#page=7)).
Fix the tables and randomness and purify the computation, retaining
private copies of measured classical transcripts. Between public H queries
the two circuits are identical, including the challenge replies above.
Let wᵢ be the squared norm of the part of the unchanged pre-query state
on the specified points or slices. Its expectation is at most `1/N` by
the independence just shown. On the rest the oracle gates coincide, so
changing the i-th gate on this state costs at most `2√wᵢ` in norm.
The triangle inequality, using unchanged prefixes and changed suffixes,
bounds the final norm distance by their sum. The probability gap for
one event is at most twice that distance by Cauchy–Schwarz. Averaging
and using `E[√wᵢ] ≤ √E[wᵢ]` gives `4 Q₂/√N` per comparison. Inactive
queries can be controlled off up to the common cap.

Finally, with unchanged H, lazy sampling of A at each new classical m
gives an unseen input to B unless two inner answers collide. Up to that
event the replies couple exactly to independent uniform values, with
consistent repeats. The collision probability is at most `Eᵣ(Eᵣ−1)/(2N)`
even for adaptive classical requests. The resulting **per-root** sums are

```
D_C + P_C(Eᵣ) ≤ 2 Q₂/N  + Eᵣ(Eᵣ−1)/(2N)
D_Q + P_Q(Eᵣ) ≤ 8 Q₂/√N + Eᵣ(Eᵣ−1)/(2N).
```

Apply the comparisons one root at a time. The public function remains
shared within each game. These are bounds for the ideal H experiment.
The first unsupported move in applying them to v3 would be treating
SHA-512 as that oracle. The [one-key bound](XMSS-BOUND.md#game-and-bound)
uses exactly this substitution. For the direct concrete inequality
the first missing number is
J, or already D in its decomposition. A secret-key PRF assumption alone
cannot supply D.

## Two workloads

Use the [interrupted schedules](BOUNDS.md#workload-and-key-counts) as
caps, including all parent calls and one committed retry per new row.
For an illustrative verification budget take one candidate per delivery
and one extra per root, plus one internal check per bottom attempt. With
U the total new rows plus bottom burns and T the total retries, set
`L = new + T + R`, `V = U + L` and `Y = 4 (V + T + R)`. Y reserves room
for history operations such as genesis, document, step and retry checks.
These are explicit experiment budgets. More submissions, bridge steps,
replay work or speculative builds require corresponding allowances.
Take `a₂ = a₃ = 2^128` **before** adding simulation.

| Profile | Records | Verifications | History | Extra SHA-512 | Extra SHA3-512 |
| --- | --- | --- | --- | --- | --- |
| 0x11 | 730,001 | 1,186,251 | 6,205,008 | 30,506,621,864 | 2,437,292,060 |
| 0x22 | 2,190,000,001 | 3,558,750,001 | 18,615,000,008 | 128,566,382,292,016 | 21,888,503,180,026 |

Only the last two columns below use the optional random function for H.
They bound the **KDF contribution alone**, rounded up to powers of two.

| Profile | Roots | E per root | Blocks | h | u | KDF classical | KDF quantum |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0x11 | 1 | 1,793 | 448 | 10 | 1,024 | 2^-382 | 2^-124 |
| 0x22 | 1 | 4,680,649 | 1,337,328 | 10 | 1,024 | 2^-382 | 2^-124 |

The [ideal-model table](XMSS-BOUND.md#two-workloads) combines these
KDF terms with X using exact values before rounding. For either class
a, at the respective enlarged budgets, the concrete upper bounds,
capped at one, are still symbolic.

```
0x11    Dₐ + Pₐ(1,793)     +       448 Xₐ(10,1024)
0x22    Dₐ + Pₐ(4,680,649) + 1,337,328 Xₐ(10,1024)
```

Run `make -C security lean` and `make -C security bounds` from the
checkout root. [CheckSigner](lean/CheckSigner.lean) checks the interrupted
prefix, boundary leaves and slot rollover against the actual projected
log. [The calculator](model/reduction.py) uses exact fractions and
[its tests](model/test_reduction.py) check both tables, multiple roots,
a partially usable tree and missing hypotheses. No XMSS estimate is
used to fill a missing term.
