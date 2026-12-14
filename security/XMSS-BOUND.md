# XMSS under one public random function

The ideal-model analysis asks for the remaining
single-key term in the [v3 reduction](REDUCTION.md#three-single-root-or-single-key-games).
This argument uses the encodings at [f946e2e](baselines/f946e2e.tar.gz).

**Result in the ideal model.** For each [interrupted workload](#two-workloads)
we can bound the probability of a located forgery, including the cost of
joint seed replacement. At 2^128 outside queries per public hash, the largest ceiling
is 2^-99 for the quantum experiment with profile `0x22`. The first unsupported step
for a concrete claim would be replacing SHA-512 by a random function.
Keep the research-only recommendation.

## Game and bound

Use one uniformly sampled function H on the finite domain of bounded
full byte strings, with `N = 2^512` possible outputs. Include all lengths
needed by the algorithms and the allowed queries. All parties use that
same table for **every** SHA-512 call. There is no oracle-dependent
advice. Keep the public SHA3-512 function G of [the original experiment](REDUCTION.md#real-experiment-and-event-f)
fixed or sampled independently. All bounds hold for each fixed G.

* Generate three independent uniform 64-byte seeds S, R and P
  (`SK_SEED`, `SK_PRF`, `PUB_SEED`) independently of H. Build a height-h
  XMSS-SHA2_h_512 tree with `s = 2^h` leaves and give out the canonical
  public key `OID || root || P`. Heights 10, 16 and 20 use U32 identifiers
  4, 5 and 6 respectively.
* Permit up to `u ≤ s` adaptive **classical** signing calls, including
  empty and repeated strings. Sign on leaves 0, 1, … in order. The
  adversary outputs one classical message and signature. It wins if
  verification accepts at the encoded in-range leaf and the message was
  never queried. The leaf may have been used. Allowing all s indices
  also covers v3's stricter width check for a partial block.
* Count at most Q₂ and Q₃ public queries to H and G, including all
  preprocessing before the public key and all work between signing
  calls. In class C these queries are classical. In class Q both are
  available coherently by XOR into an answer register. The argument
  permits arbitrary H-independent computation, including access to G,
  between H calls. Thus Q₃ can take its full enlarged value.

Let `Build, Sign, Verify` be the [whole-message costs](REDUCTION.md#inequalities-and-budgets)
for this height. For either class set

```
q = Q₂ + Build + u Sign + Verify
T = s · 131 · 15
```

Then the single-key success probabilities satisfy

```
X_C(h,u) ≤ min(1, [q(q−1)/2   + T (q+1)]    / N)
X_Q(h,u) ≤ min(1, [400(q+1)³ + T (2q+1)²] / N).
```

The first term in each numerator pays for one observable collision
anywhere in the challenger. The second pays for predicting a hidden
value at any leaf, chain and earlier step. The proof below uses neither
a random-message assumption nor independent success events.

## What the verifier forces

Write `[d]` for a 64-byte big-endian integer and `A(t,j,k,b)` for the
32-byte address consisting of four zero U32 words followed by the four
U32 words leaf t, chain j, step k and selector b. With t and j fixed,
the [actual WOTS+ chain](lean/Cylor/Wots.lean) is

```
x₀    = H([4] || S || P || A(t,j,0,0))
Kₖ    = H([3] || P || A(t,j,k,0))
Mₖ    = H([3] || P || A(t,j,k,1))
xₖ₊₁  = H([0] || Kₖ || (xₖ XOR Mₖ))       0 ≤ k < 15.
```

[Signing](lean/Cylor/Xmss.lean) sets `r = H([3] || R || be32(t))`, where
`be32` here means **32 bytes**. A candidate may supply any r. Both sides
use `H([2] || r || root || [t] || message)`. There is no assumption that
r is independent of the address computations. The common prefix 3 even
permits identical inputs if the remaining bytes coincide.

The [L-tree and Merkle tree](lean/Cylor/Merkle.lean) both use
`H([1] || key || maskedLeft || maskedRight)` with fixed-width fields.
Key and masks use prefix 3 with P and selectors 0, 1 and 2. The eight
address words are `0,0,0,type,leaf,level,index,selector`, with type 1
and leaf t in the L-tree and type 2 and leaf zero in the Merkle tree.
See also [RFC 8391 §§3–4.1](https://www.rfc-editor.org/rfc/rfc8391#section-3).
The proof uses the v3 prefix-4 expansion above.

**Record only classical challenger calls** to H during construction,
signing and the final verification. Let B be the event that two distinct
recorded inputs have the same answer. Reusing the same input is harmless.
Consider a winning transcript outside B.

1. The [index check](lean/Cylor/Xmss.lean) gives a valid t, so the path
   length, address at each level and left/right order agree with the
   genuine path for t. Starting at the equal roots, equal node outputs
   imply equal full inputs by absence of B. The masks agree and XOR
   cancels. Hence the two children agree, in particular the child on
   this path. Continue to the leaf. The genuine evaluations are already
   recorded by construction.
2. Repeat the same argument through the L-tree. Its widths are
   `131, 66, 33, 17, 9, 5, 3, 2, 1`. An unpaired last node is carried
   identically, so equality there needs no hash inference. This recovers
   agreement of all 131 endpoints.
3. For chain j let p be the candidate digest's j-th WOTS+ digit. The
   verifier starts at the supplied signature element and applies steps
   p through 14. The genuine suffix starts at xₚ and ends at the same
   endpoint. If the starts differ, the suffixes merge at some common
   step with distinct predecessors. Using the same key and XOR mask
   gives different recorded prefix-0 inputs and equal outputs, implying B.
   Thus the candidate element is exactly xₚ, including at p = 15.
4. If t has signed, its message differs from the candidate by freshness.
   The prefix-2 inputs differ since the earlier fields have fixed lengths.
   Their digests therefore differ outside B. Some candidate digit must be
   **strictly smaller** than the corresponding signed digit. Otherwise
   all 128 message nibbles are at least as large, with a strict increase
   somewhere. The checksum, the sum of 15 minus each nibble, strictly
   decreases, so one of its three big-endian digits decreases. If t has
   never signed, some candidate digit is below 15 anyway. All three
   checksum digits equal to 15 would encode 4095, above the maximum 1920.

Consequently the signature supplies xₚ for some triple `(t,j,p)` with
`0 ≤ p < 15` where t never signed or signed at digit greater than p.
The [Lean checks](lean/Cylor/WotsFreshness.lean) prove `earlier_digit`,
`before_endpoint`, `address_inj` and `chain_match` for the implementation,
alongside the existing `digest_byte`, `checksum_exact`, `chain_add` and
[`climb_path`](lean/Cylor/Merkle.lean). The tree comparison and probability
arguments here are on paper.

## Charging B once

Simulate the challenger with a cache of the genuine tree. Include its
evaluations as queries, giving at most q calls in total. Save its classical
input/output pairs in a private log and output any colliding pair in that
log. This detects B even if the adversary uses coherent queries. The
simulation never measures or copies the adversary's quantum queries.
It needs one run, at most `Build + u Sign + Verify` log entries and a
classical comparison of these entries, with no further H calls. A
dictionary or sorting suffices. The input length cap also bounds storage
per entry. G can be fixed as part of the H-independent computation.

Classically, each new input has a uniform answer against all previous
ones, giving `Pr[B] ≤ q(q−1)/(2N)`. For quantum access apply
[Chung, Fehr, Huang and Liao, Theorem 5.29](https://arxiv.org/pdf/2010.11658#page=21)
to this collision-output algorithm. Their finite input set includes
variable-length strings, the output group is our bitwise XOR group of
size `M = N`, and we use parallelism `k = 1` with q sequential queries.
Classical calls are basis queries. One may retain private measurement
records and pad unused query slots with a query into a uniform answer
superposition. The theorem gives

```
Pr[B] ≤ (2e(q+1)√(10(q+1)) + √2)²/N ≤ 400(q+1)³/N.
```

This is an output bound. It requires no event about a collision among
unobserved quantum queries.

## Hiding one earlier value

Fix a triple `(t,j,p)` before the run. We will bound an event **without
conditioning on absence of B**. Abort for this triple if its prefix-3
step keys K₀ through Kₚ repeat. Such a repeat already implies B in the
real experiment, since the addresses differ and construction uses every
step. Also abort before answering a request at t if its digit on j is
at most p. This cannot remove an outside-B win witnessed by this triple.
On any other run test just whether the output has leaf t and its j-th
element equals xₚ. Allow any message and ignore verification and all other
digits in this test. Call the resulting event W. The output contains
at most one guess at that fixed coordinate.

### Two coupled tables

Draw a base random table H and all seeds. For the comparison we can fix
P, R and the whole prefix-3 restriction of H. This fixes the step keys,
masks, randomizers and the first abort decision. The remaining entries
are still independent uniform because the prefixes have fixed length.
If the keys repeat both runs lose. Otherwise proceed as follows.

* Sample independent uniform starts for **all** `s · 131` chains. Use
  x₀ for the selected start. Sample independent uniform x₁ through xₚ₊₁
  for the selected chain. All these draws are independent of H and the
  seeds.
* Form H′ by setting all genuine prefix-4 start inputs for S and P to
  the sampled starts. Also set the p+1 inputs
  `[0] || Kₖ || (xₖ XOR Mₖ)` to xₖ₊₁ for `0 ≤ k ≤ p`. Keep all other
  entries. The starts have distinct addresses. The step inputs have
  distinct keys and the two families have different prefixes.
* With H′, these are exactly the genuine chain values. For each fixed
  S, one can expose the start entries first, then the step entries in
  increasing k. Each next location is determined by exposed values and
  is fresh, with a fresh uniform answer. Fill the remaining entries
  independently. Thus H′ has precisely the required conditional uniform
  law with those exposed values, including when an answer happens to
  equal another sampled string. The table is defined from the outset,
  including for preprocessing queries.

Use the **same circuit** with H′ and H. Give it all other sampled starts
and xₚ₊₁, with no access to S or x₀ through xₚ except through its oracle.
Build the full public key using xₚ₊₁ as the starting point for the
selected suffix. For a signing query at t first compute the ordinary
randomizer, compression and digits. Abort as specified or advance from
xₚ₊₁ to the requested digit. Other chains start at their supplied values.
Return the usual path and signature. Cache the prefix-3 keys used for the
abort check as part of construction. This fits the same q bound. There
is no need to evaluate the omitted prefix of the selected chain.

With H′ this has the exact distribution of the stopped real run, including
all public queries and signatures. With H, the entire computation through
the output is independent of S and x₀ through xₚ. In particular xₚ₊₁ is
independent of those hidden values. Repeated messages, accidental equality
of seeds and correlations among **public** hash evaluations require no
special exclusions. W uses xₚ only in the final comparison outside the
circuit. With the base table its probability is at most `1/N`.

### Cost of changing tables

Let D be the set of locations assigned above, even if the old answer
happens to agree. For every fixed query input in the base computation,
averaging over the hidden values gives probability at most `1/N` of
membership in D.

* At prefix 4 the next 64 bytes must equal S, regardless of the number
  of genuine starts.
* At prefix 0 the next 64 bytes select **at most one** k among 0 through
  p, by the step-key check. The remaining field then specifies one hidden
  xₖ by the fixed XOR mask. No other prefix can match.

For class C couple identical coins up to the first query in D. The union
bound on the base queries and the final guess gives `Pr[W] ≤ (q+1)/N`
in the stopped real run.

For class Q use a query hybrid, in the spirit of
[Bennett et al., §3](https://arxiv.org/pdf/quant-ph/9701001#page=7).
The following norm argument gives the constants. Fix the tables and
draws, purify the common circuit and keep copies of classical measurement
outcomes private. Use exactly q H gates. Between gates, on each branch
run to the next H query or to termination, retaining the classical
control state. Route the pending query to the common gate. For a finished
or aborted branch use a dummy input with a uniform answer superposition,
which XOR leaves unchanged. This works for adaptive calls and early stops
without charging extra queries beyond q.

Let wᵢ be the squared norm on active query inputs in D just before gate i
in the **base** run. Hold the base table and all the circuit's other
inputs fixed and average over S and x₀ through xₚ. The base query state
is fixed in this average. Each input contributes its squared weight
times at most `1/N`, so `E wᵢ ≤ 1/N` also after averaging over all draws.
Each oracle gate change costs at most `2√wᵢ` in vector norm since the
gates agree off D and on dummy queries. Telescoping with base prefixes
and changed suffixes, the distance between final states ψ′ and ψ obeys

```
‖ψ′ − ψ‖ ≤ 2 Σᵢ √wᵢ
E ‖ψ′ − ψ‖² ≤ 4 q Σᵢ E wᵢ ≤ 4 q²/N.
```

Use the same success projector Π for both states for each draw. It may
depend on the hidden xₚ. The triangle inequality in the mean-square norm,
and contraction by a projector, give

```
√Pr[W with H′] = √E ‖Πψ′‖²
               ≤ √E ‖Πψ‖² + √E ‖ψ′ − ψ‖²
               ≤ (1 + 2q)/√N.
```

Squaring gives `(2q+1)²/N`. This compares success amplitudes before
squaring. There is no measurement of a challenge query or assumption
that hidden values remain independent in the changed run.

Finally, outside B every win is covered by at least one of the T stopped
tests. Each test agrees with the original run until its abort. Sum their
individual probability bounds and add the **single** bound on B. The
tests need no common modified oracle and make no independence claim.
This proves both inequalities.

### A finite check of the comparison

[`test_coupled_tables`](model/test_reduction.py) takes one-bit values,
two starts keyed by the same secret bit and two distinct step keys.
It hides x₀ and x₁. For all four mask pairs it enumerates every base
table, seed and choice of four programmed answers, 32,768 runs in total.
It compares the joint distribution of the seed, resulting table, other
start, x₂ and x₁ with direct chain evaluation. For each base table,
other start and x₂ it also checks that all eight hidden triples occur
equally often and each possible query hits D on exactly four of them.
The general quantum bound uses the norm argument above.

## Two workloads

Apply the [joint replacement and block reduction](REDUCTION.md#inequalities-and-budgets)
with H ideal throughout. Each example has one root, `h = 10`,
`u = 1024` and `T = 2,012,160`. Use the [same simulation costs](REDUCTION.md#two-workloads)
and `2^128` outside queries to **each** public function. The KDF uses
`Q₂ = 2^128 + extra₂`. For X we conservatively give the single-key
adversary all Q₂ queries, even though the reduction's allowances already
include room for challenger work. Charge the challenger again in q so
the collision algorithm can execute it directly. This adds
`6,707,196 + 1024 · 6,028 + 6,456 = 12,886,324` queries. G retains
`Q₃ = 2^128 + extra₃`.

For E expansion inputs per root, use the [KDF ceilings](REDUCTION.md#optional-bound-for-a-single-public-random-function)
`2 Q₂/N + choose(E,2)/N` and `8 Q₂/√N + choose(E,2)/N` respectively.
For identical workloads on R roots and K total blocks use
`min(1, R · KDF + K · X)` with full deployment budgets per game.
For `0x11` use E = 1,793 and K = 448. For `0x22` use E = 4,680,649
and K = 1,337,328. Use exact
fractions through composition, then round **each displayed ceiling**
up to a power of two.

| Profile | Class | q minus 2^128 | KDF per root | XMSS per key | Located forgery |
| --- | --- | --- | --- | --- | --- |
| 0x11 | Classical | 30,519,508,188 | 2^-382 | 2^-256 | 2^-248 |
| 0x11 | Quantum | 30,519,508,188 | 2^-124 | 2^-119 | 2^-110 |
| 0x22 | Classical | 128,566,395,178,340 | 2^-382 | 2^-256 | 2^-236 |
| 0x22 | Quantum | 128,566,395,178,340 | 2^-124 | 2^-119 | 2^-99 |

All four ideal-model ceilings are below one. The quantum `0x22` sum
before rounding lies between 0.996 and 0.997 times 2^-99. Recompute
the sum if the budgets or collision constant change. The generic collision
term dominates at these budgets. A collision need not give a forgery, so these
ceilings do not predict attack costs. The [history disagreement event](BOUNDS.md#from-acceptance-to-events)
still has its separate policy and SHA3-512 terms.

Run `make -C security bounds` for the [exact calculation](model/reduction.py)
and [regression checks](model/test_reduction.py), and `make -C security lean`
for the audited deterministic statements. Independent review
remains separate.
