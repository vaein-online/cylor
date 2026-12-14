# Is Cylor v3 quantum resistant?

[Run the Lean reference](REFERENCE.md) with `make -C security demo`.
For proofs, public vectors and local recovery in one command, run
`make -C security conformance` from the checkout root.

> **Research only.** The [assurance table](ASSURANCE.md) covers v3, history
> revision 2 and recovery. The estimates below concern the v3 signature.
> [History binding and audit coverage](ACCEPTED.md) have separate arguments.

**No concrete classical or quantum level is established.**

1. **Proved in Lean.** Under a pinned honest signer's key, acceptance on a
   context and document never submitted to XMSS implies a forgery in one
   of that signature's own XMSS records. Freshness counts even invocations
   whose results were lost. This implication holds however the bytes were
   produced. It gives no probability of producing them.
2. **Search estimates.** The [idealized examples](#numbers) give about
   2^256 quantum iterations for a single target and about 2^224 for one
   theoretical many-target scenario with 2^64 public signatures.
3. **Probability bounds.** The [assessment](BOUNDS.md) traces the
   hypotheses term by term and counts exposed keys for `0x11` and `0x22`.
   The [conditional reduction](REDUCTION.md) accounts for shared hashes
   and interrupted signing. A [single ideal function for SHA-512](XMSS-BOUND.md)
   gives numerical bounds for a located forgery. The separate history
   calculations use an ideal function for SHA3-512.

The [offline verifier](VERIFY.md) carries statement 1 to real bytes: Lean
proves that a key and signature it accepts are records the proved verifier
accepts, at the address it returns.

**Reserve each physical position before signing and invoke XMSS there at most once.**
The [Lean allocation proof](ALLOCATOR.md) covers parent certificates and messages,
including interruptions and changes of owner. The [protected backend
contract](BACKEND.md) specifies the service and storage assumptions. Its
tests run in simulation and on [a signing service with PostgreSQL 17](POSTGRES.md).
The [Lean signer](SIGNER.md) produces
v3 signatures from these transitions and a storage contract. The
[history publisher and reader](HISTORY.md) run revision 2 on those
signatures. The [local research store](LOCAL.md) runs them across
process restarts. Restoring a snapshot can reuse signing positions or
roll back reader checkpoints.

Run the offline suite with the [native build dependencies](#native-digests-and-v3-derivations).
The [external comparisons and PostgreSQL checks](ASSURANCE.md#repeat-the-review)
run separately.

```
cd security && make check
```

```
Build completed successfully.     Lean proofs compiled and audited
PASS  rejected missing theorem    The last negative fixture behaved as expected
PASS  backend contract            Simulated writes, handoff, recovery and stale-worker detection
PASS  allocator                   Lean and Python agreed on 6,724 complete toy traces
PASS  256 profile dimensions      All 2,304 history frames matched before hashing
PASS  256 record layouts          All 103 binary cases matched, including the public vectors
PASS  signer                      All 2,567 XMSS inputs matched across three profiles
PASS  publisher                   All 1,612 steps matched SQLite across two profiles
PASS  reader                      All 28 intervals matched SQLite in compact and archive mode
Ran 12 tests ... OK               native digests, HKDF, v3 derivations, disclosures, WOTS+ and failures
PASS  XMSS                        Both height-10 endpoints and six paths at heights 16 and 20
Ran 4 tests ... OK                v3 roots, child descriptors, key selection and disclosures
Ran 1 test ... OK                 v3 signing in one slot: restart, storage faults, owners and exhaustion
PASS  verification                Lean and Python agreed on 2,885 cases of real signature bytes
PASS  chain transport             Lean and Python agreed on 347 steps, with and without held certificates
PASS  signed actions              Lean and Python agreed on 87 snapshots each for the hash and ordered sets and maps
PASS  bridges                     68 cases including all 28 intervals and 10 exact conflict tuples
Ran 3 tests ... OK                history on real signatures: a fresh root, the public vector's readers, long walks
Ran 1 test ... OK                 local reader restart, exclusion and scope checks
Ran 2 tests ... OK                reference CLI, burned address, exact retry and coverage after restart
Ran 4 tests ... OK                v3 signing: the published vector, child activation and rollovers
Ran 5 tests ... OK                history on real signatures: also all 28 intervals and the vector signed in Lean
Ran 4 tests ... OK                local store recovery and exhaustion against SQLite
PASS  verification, whole corpus  29,727 cases, one flipped bit in every signature byte
PASS  chain transport, §9 root    1,105 steps: the model's signer, both rollovers, a second root, the cost
ALL CHECKS PASSED                 model: spec §9 test vector reproduced, 18 checks
Ran 12 tests ... OK               history: coverage, comparisons and local recovery
(tables)                          the numbers quoted in this file
```

## Compare the application clients

Run `make -C security rust-client` for the [standalone Rust example](client/rust-example/README.md)
and the [Python v1 cases](CLIENT.md). The PostgreSQL 17 job checks both
clients against Lean, including recovery after a lost reply. This adds
Rust and a disposable signing service to the prerequisites for that job.

## Check what a reader can reconstruct

Run `make -C security symbolic` for the [Verifpal models](symbolic/README.md)
and their [Python example](model/test_symbolic.py). A reader can recover
an earlier disclosure and an intermediate commitment while still missing
two signed documents. The models check passive observations at one and
two sessions. This separate CI job needs Rust 1.98 or later and stays
outside `make check` and `make conformance`.

## Check the Lean proofs

From the repository root, run the same command as [CI](../.github/workflows/lean.yml).
It needs Make, Python 3 and [elan](https://github.com/leanprover/elan) with the
[pinned Lean toolchain](lean/lean-toolchain).

```sh
make -C security lean
```

The default Lake target [ProofAudit](lean/ProofAudit.lean) imports
[Cylor](lean/Cylor.lean). It requires every proof module under `lean/Cylor/`
to be imported and every name in `required` to be a theorem. For every safe
declaration in those modules and the root, the collector of Lean's
[`collectAxioms`](https://github.com/leanprover/lean4/blob/v4.15.0/src/Lean/Util/CollectAxioms.lean)
follows dependencies through types and values. It skips what an earlier
declaration that passed has already covered. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. A placeholder (`sorryAx`), native evaluation
(`Lean.ofReduceBool`) or any other axiom fails the build. Compiler-generated
unsafe code stays outside the logic. The audit also rejects `@[extern]`
declarations in the proof modules, including declarations with no axioms.

When adding a proof module, import it through `Cylor.lean` and add the names
of results that must remain available to `required`. The audit checks the
axioms of new declarations automatically. Changes to a theorem's statement
or its hypotheses still need review.

[The regression tests](test_proofs.py) build a temporary copy without the
checkout's Lake cache, repeat with the new cache, then exercise failing cases.
Each negative case must fail with its expected diagnostic. The clean build
also checks newly added files that are outside the cached import graph.

## Native digests and v3 derivations

Use x86-64 Linux with the pinned Lean toolchain, a C11 compiler, Make,
Python 3.10+, `pkg-config` and system OpenSSL 3 headers and libcrypto.
On Ubuntu install `build-essential`, `pkg-config` and `libssl-dev`.
The linker searches the directory from `pkg-config --variable=libdir libcrypto`
first so it can resolve the system library's glibc dependencies. From the
repository root, run either target.

```sh
make -C security crypto
make -C security crypto-nist
```

The first runs offline with the toolchain installed. The second also
downloads two pinned NIST ACVP JSON files into `security/.build/`, checks
their SHA-256 checksums on every run and sends all byte-aligned functional
cases through the linked Lean executable. Expect
[1,024 SHA-512](https://github.com/usnistgov/ACVP-Server/blob/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SHA2-512-1.0/internalProjection.json)
and [86 SHA3-512](https://github.com/usnistgov/ACVP-Server/blob/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SHA3-512-2.0/internalProjection.json)
matches. To inspect the linked library and local provider configuration, run
`ldd security/lean/crypto/.lake/build/bin/checkCrypto` and `openssl list -providers`.

### What the executable trusts

The [native Lake package](lean/crypto/lakefile.lean) depends on the proof
package. Only [CylorOpenSSL](lean/crypto/CylorOpenSSL.lean) binds the
[two C entry points](lean/crypto/digest.c). Both borrow the input for one
[EVP_Q_digest](https://docs.openssl.org/3.5/man3/EVP_DigestInit/)
call with the configured providers. The algorithm names are fixed. The
input's byte count includes embedded zeros. C returns a fresh array only
on success with exactly 64 bytes. Lean checks the size again. Failure
raises an `IO.Error` without exposing input bytes. Callers must propagate
that error separately from an invalid signature verdict. The
[key setup](SETUP.md#when-a-digest-call-fails),
[verifier](VERIFY.md#what-lean-proves),
[chain transport](COMPACT.md#what-lean-proves),
[reserved signing](SIGNER.md#when-a-digest-call-fails),
[publisher admission and row construction](PUBLISHER.md#when-a-digest-call-fails) and
[history reader](READER.md#when-a-digest-call-fails) do this. Lean shows
that each run ends in an error or returns the result of the run without
failures.

[Hashes](lean/Cylor/Crypto.lean) takes a monad and two digest functions.
Use `Cylor.Crypto.openSSL` for `IO` and `ofPure` for total model functions
in `Id`. Lean implements [HMAC](https://www.rfc-editor.org/rfc/rfc2104),
[HKDF](https://www.rfc-editor.org/rfc/rfc5869#section-2) and the
[v3 labels, seed derivation, Link and root identifier](lean/Cylor/Seeds.lean).
HKDF expansion returns `none` for a key shorter than 64 bytes or a request
over 16,320 bytes. V3 uses exactly the first 64-byte block. C receives
no protocol parameters and makes no XMSS, verification or state decisions.

The audited theorem `Cylor.Crypto.V3.root_eq` identifies the pure root
computation with `Signing.root` for the same material and hash function.
Agreement of each successful foreign call with that function is an
assumption. `openSSL_answers` in [CylorOpenSSL](lean/crypto/CylorOpenSSL.lean)
carries it through Lean's length check. The provider then
ends in an error or answers as the function does. The C ABI, memory
ownership, Lean compiler and runtime, OpenSSL and provider configuration
remain trusted. The native package containing `openSSL_answers` sits
outside the proof audit. These tests give no
side-channel, secret-erasure or cryptographic certification guarantees.

### What the native checks cover

- The [fixture driver](lean/crypto/CheckCrypto.lean) emits intermediate
  seeds. Use only public test inputs. The [Python comparison](model/test_crypto.py)
  checks empty and binary messages, [RFC 4231](https://www.rfc-editor.org/rfc/rfc4231)
  HMAC vectors, a separate OpenSSL HKDF fixture and Python HMAC expansion
  through block 255. It also compares both blocks of profile `0x22`,
  nonempty slot paths, tails, links and endpoints. The
  fast [§9 root identifier](../docs/cylor-xmss-spec.md#9-reproducibility-checks)
  check uses two fixed Merkle roots. The [setup comparison](SETUP.md)
  regenerates both trees in Lean and Python and compares the complete
  public key, identifier and descendants. Python supplies full v3 signing
  and verification for the [history comparison](#comparing-signed-histories).
- The [signing comparison](SIGNER.md#what-the-tests-check) runs the Lean
  signer against a store in memory. `make crypto` covers one slot of
  profile `0x00`. `make signing` also reproduces the first §9 signature
  byte for byte and compares every later signature with Python across
  restarts, lost writes, replaced owners, both rollovers and exhaustion.
- The [local store comparison](LOCAL.md) kills a process before and
  after writes. `make recovery` checks reservation, activation, publication,
  retry, reader coverage, retained conflict evidence and exhaustion.
- The [PostgreSQL service check](POSTGRES.md#what-the-checks-show) runs the
  backend contract on the signing service and a disposable PostgreSQL 17
  primary. [CI](../.github/workflows/lean.yml) runs `make -C security postgres`
  in its own job on pushes to `main` and pull requests. The target stays
  outside `make check`. Locally it also needs the PostgreSQL 17 server
  programs, `libpq-dev` and `pkg-config`. Run `make postgres-recovery`
  with `pg_basebackup` for [process kills, stale workers and physical
  restores](RECOVERY.md). On Linux, `make postgres-accounts` runs the
  service checks with [separate accounts and peer authentication](POSTGRES.md#separate-accounts)
  in a rootless Podman container. Use `make postgres-witness` there for
  [supervised recovery with an independent journal](WITNESS.md). Run
  `make pilot` for the [document publisher and two readers](PILOT.md)
  through recovery and both changes of root. These container tests run manually.
- The [chain transport](COMPACT.md) rebuilds a detached signature from
  the parent certificates a chain holds and a shorter payload, then runs
  the offline verifier. `make crypto` compares 347 steps with Python:
  first use, both rollovers, restored states and damaged or foreign
  certificates. It also fails one digest call at a time: each such step
  is an error and stores nothing. `make compact` repeats them with the
  model's signer on the §9 root.
- The [application rule](COMPACT.md#applying-a-signed-action-at-most-once)
  binds each signed identifier to the first accepted body and distinguishes
  exact retries from conflicts. Only the first use takes effect. The
  comparison includes a conflict that updates the held certificates and
  a fork that undoes it. Lean proves both indexed rules recover the
  original verdicts and effects on every history. The
  [persistent 2–3 tree](COMPACT.md#checkpoints-after-every-action) bounds
  whole-key comparisons and path copying even after a restore.
  `make action-checkpoints` measures both hash and ordered rules with and
  without retaining every root. `make action-index` [compares the list and
  hash set](COMPACT.md#cost-of-the-consumed-set). Both exclude verification.
- A [separately linked C test](lean/crypto/test_digest.c) supplies failure
  status and wrong output lengths. With only OpenSSL's null provider
  active, the Lean driver exercises both parent and bottom reservations
  in the [allocator](lean/Cylor/Authority.lean). After a failure before
  XMSS, it interrupts, checks that no record can be delivered or child
  installed, recovers and reserves the next position. This exercises the
  model's transitions. A live signer still needs durable, fenced storage.

## WOTS+ inside an XMSS block

[Wots.lean](lean/Cylor/Wots.lean) implements the 64-byte, base-16
[WOTS+ operations](https://www.rfc-editor.org/rfc/rfc8391.html#section-3.1).
For leaf `q` and chain `j`, [v3 §4](../docs/cylor-xmss-spec.md#4-key-generation-and-disclosures)
fixes the start as SHA-512 of the 64-byte domain 4, `SK_SEED`, `PUB_SEED`
and the address `(0,0,0,0,q,j,0,0)`. At step `k`, the last two U32 words
become `(k,0)` for the key and `(k,1)` for the mask. Both use the
[SHA-512 PRF](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.1).
The keyed function F hashes the chain value after XOR with the mask.

Lean proves that each pair of digits recovers one digest byte, high nibble
first, and the final three digits encode the sum of `15 − d` over the 128
message digits. The sum is at most 1,920. For any deterministic digest
function, `chain_add` proves that successive walks compose at the correct
step address. Given the honest element at step `d` of every chain,
`reconstruct_honest` proves that the remaining `15 − d` steps recover
the entire generated key. This covers both zero-step cases. It establishes
neither hash hardness nor unforgeability.

Run `make -C security lean crypto` to audit the proofs and compare with
[Python](model/test_crypto.py). The tests check each of the 131 digits,
signature elements and endpoints, the exact 8,384-byte encoding, checksum
carries, changed inputs and provider failures. For leaf `0xABCDE`, they
compare every SHA-512 input and output in key generation, including the
131 starts and 1,965 keyed and masked steps. To reproduce the three
[§9](../docs/cylor-xmss-spec.md#9-reproducibility-checks) fixtures, generate
the Python signature as in [published()](model/test_records.py). The
9,092-byte XMSS records start at offsets 397, 9,885 and 19,045. For each
record `s`, use `h_msg(s[4:68], root, 0, input)` with that block's root and
the corresponding child or message input. Hash `s[68:8452]` with SHA-512
to obtain the expected WOTS+ signature hash.

Only the [fixture driver](lean/crypto/CheckCrypto.lean) signs at a
caller-selected leaf. Its trace exposes private chain starts, so use
public data only. [Single-tree XMSS](XMSS.md) signs the allocator's
reserved leaf and checks the expected index, L-tree and Merkle path.
See the [reproduction commands](XMSS.md#reproduce-the-comparisons)
for the exact C harness, public fixtures and full-tree coverage.

## Disclosures within one slot

For [v3 §4](../docs/cylor-xmss-spec.md#4-key-generation-and-disclosures), fix the
profile, instance identifier `N` and slot path `P`. Each link computes
`SHA3-512(F("link", cfg, N, path(P), x))`. The [basic walk](lean/Cylor/Disclosure.lean)
starts from a single value. The [signer](SIGNER.md#disclosure-checkpoints)
also retains every 32nd value on the walk to the endpoint.

| Operation | Starting value | Links | Result |
|---|---|---:|---|
| `V3.endpoint` | Derived tail `z[b]` | `b` | `z[0]` |
| `V3.disclosure` | Derived tail `z[b]` | `b − (i + 1)` | `z[i+1]` |
| [`Checkpoints.read`](lean/Cylor/Checkpoints.lean) | First stored `z[j]` with `j ≥ i + 1` | `(b − (i + 1)) % 32` | `z[i+1]` |
| `V3.verifyDisclosure` | Supplied disclosure | `i + 1` | Whether the result equals the descriptor's endpoint |

Positions have type `Fin p.width`. Check the bound before constructing a
position from the wire, then verify the XMSS signature before running the
chain check. The last position discloses the tail itself.

`Disclosure.reaches_endpoint` and `Disclosure.gap` prove the link counts
for any deterministic function. In particular, for `i < j`, walking
`j − i` links from disclosure `j` recovers disclosure `i` in the same slot.
`V3.link_eq` identifies the exact framed input. `V3.disclosure_endpoint`,
`V3.disclosure_gap` and `V3.verifyDisclosure_iff` specialize the results to
the executable calculation with total hash functions. The native provider
assumptions above still apply.

At positions 17 and 20 the relation holds even if interrupted reservations
consumed 18 and 19 without producing signatures. Anyone with disclosure
20 can compute those two intermediate values. The links contain no document
or [publication record](PUBLISHER.md) and give no evidence that either
document was signed, committed or delivered.

Run `make -C security lean crypto` from the repository root to audit the
proofs and compare seven pairs with the [Python chains](model/cylor.py).
The [tests](model/test_crypto.py) cover first and last positions, the
1,023 to 1,024 XMSS block change within one chain, and the rollover from
`(0,0,2047)` to `(0,1,0)`. The two bottom slots have separate endpoints.
Their parent disclosures at positions 0 and 1 remain one link apart.
Profile `0xF7` exercises 65,536 verification links at the maximum depth
of 16 levels.

## Checked bytes and history frames

Use [Cylor.Wire](lean/Cylor/Wire.lean) at the byte boundary. `ofArray` and
`toArray` convert between Lean's `ByteArray` and the proof model's `Bytes`
without interpreting text. Prefix readers return a value and the unused
suffix. Apply `finish` at the object boundary to reject trailing data.

For example, `readUInt .u32 [0, 0, 0, 7, 9]` returns `some (7, [9])`.
The same input to `decodeUInt .u32` returns `none`. The theorem `uint_iff`
proves that decoding succeeds exactly when encoding that value reproduces
the entire input. The same rule covers [frames](lean/Cylor/Frame.lean)
and [paths](lean/Cylor/Profile.lean). Frame parsing checks the marker,
lengths and count. Each operation still has to select its label and fields.

Use `Profile.ofByte` on the trusted profile and `p.readPath n` with the
expected number of positions. The root uses zero and a complete address
uses `p.depth`. All size arithmetic uses `Nat`. At profile `0xFF` the
last index is 2^384 − 1. The terminal count 2^384 cannot be encoded as an
index. A reader can parse any U384 before checking a signed claim against
its physical ordinal. The [publication encoders](lean/Cylor/HistoryFrames.lean)
reject indices at or above the profile capacity.

`make -C security lean` runs the [comparison](model/test_wire.py) against
the [Lean driver](lean/CheckWire.lean). It checks every profile at zero,
half capacity and the final index. Each case compares the context, document
frame and step frame using fixed binary inputs, including a 257-byte document
containing every byte value. The test captures Python's hash inputs and supplies
a synthetic digest to the step. It reports the first differing profile, index,
field and byte offset. These checks cover framing independently of hashing,
signature verification and reader state.

## Canonical keys, signatures and history records

Start with the application's pinned key. This function reads a detached
signature and returns its unauthenticated fields.

```lean
import Cylor.Records
open Cylor Cylor.Wire

def parseDetached (pinned input : Bytes) : Option Signature := do
  let key ← TrustedKey.decode pinned
  (signature key.profile).decode input
```

[Keys](lean/Cylor/Keys.lean) checks the v3 header and the height-specific
identifier of every XMSS block, including in child descriptors.
[Records](lean/Cylor/Records.lean) uses the pinned profile for the initial
length check, leading byte, child count and final message. The position
selects an existing block and fixes the encoded leaf, including when
only 512 leaves of a height-10 tree are usable.

Each [codec](lean/Cylor/Codec.lean) has a checked `encode` and `decode`.
Use these at object boundaries. The underlying `put` assumes a valid value.
`Codec.roundtrip` proves that every valid value survives encoding and
decoding. `Codec.decode_iff` proves that success is equivalent to checked
serialization reproducing the entire input. `Codec.consumed` also gives
the exact suffix after a prefix read. The layout size proofs connect
these results to `Profile.sizes` for every profile.

For [history revision 2](lean/Cylor/HistoryRecords.lean), use
`historyPackage p` and `skipEntry p`. Pass the expected gap to
`foldBridge p count input step init`. It checks the quotient and remainder
of the byte length before reading any entry. `foldBridge_iff` proves
that the result is a left fold over exactly that many canonical entries
in wire order. The reader still has to authenticate the endpoint and
check the commitment and address order. Parsing alone establishes no
signature validity, disclosure relation or audit coverage.

### Reproduce the binary fixtures

From the repository root, run the same comparison as `make -C security lean`
and keep its inputs for other conformance tests.

```sh
(cd security/lean && lake build)
python3 -B security/model/test_records.py --published --dump security/.build/records
```

The [generator](model/test_records.py) writes raw `.bin` files and a
headerless `cases.tsv`. In order, the tab-separated columns give the
filename, decimal trusted profile, reader, expected bridge entry count
(zero for other readers) and expected parse result. The [Lean driver](lean/CheckRecords.lean)
checks layout arithmetic for all 256 profiles and re-encodes every accepted
file. Python compares the decoded fields and rejection results.

The 97 synthetic cases exercise profiles `00`, `22`, `16`, `18` and `FF`
in hexadecimal, including the last U384 index, malformed fields, mismatched
leaves, wrong identifiers and a profile substitution with identical lengths.
The six additional `--published` cases use Python to generate the public
[v3](../docs/cylor-xmss-spec.md#9-reproducibility-checks) and
[history](../docs/cylor-xmss-history.md#reproduce-the-results) examples.
At `0x22` the key, signature, package and skip entry have 397, 28,137,
28,249 and 76 bytes respectively. `v3-damaged-auth.bin` also decodes
exactly, while the Python verifier rejects its altered authentication path.

## Comparing signed histories

Pass the two documents with their packages to
[`Cylor.History.compare`](lean/Cylor/Comparison.lean). Pin a single
profile, root identifier, application, SHA3-512 provider and v3 verifier.
`inspect` checks the package layout, reconstructs the signed context and
requires verification before using the address. A bad signature, wrong
genesis or impossible signed index makes comparison inconclusive.
Provider errors propagate separately.

The [bridge checker](lean/Cylor/Bridge.lean) represents the lower bound
on the next ordinal as `Head.nextOrdinal`. This is zero at genesis and one past
the preceding ordinal elsewhere. With `g` missing records, the arriving
ordinal must be at least `nextOrdinal + g`. Larger jumps are fine. An endpoint
contradiction takes priority even over a malformed bridge.

For a positive gap, `foldBridgeM` checks the byte count by division and
extracts one bounded slice at a time. The accumulator tracks the logical
index, commitment, next physical bound and whether order still holds.
An order failure alone cannot stop hashing. Only the signed predecessor
can confirm the supplied claims. From genesis the reader reports a
confirmed order failure as `impossible`. Between signed records it reports
`conflict` and retains the bridge.

The following theorems use deterministic hashes and verification.

- `foldBridgeM_eq` and `scan_run` connect the executable byte loop to
  canonical decoding and [`History.run`](lean/Cylor/History.lean).
  `checkBridge_eq` relates the [reader’s](READER.md) list input to the
  byte-array scan. Both use the same step and classify the same result.
  `bridged` proves strict order through both boundaries and an exact
  opening of the arriving predecessor. `order_conflict` characterizes
  authenticated violations when the endpoints leave enough space.
- `compare_swap` preserves the verdict and any required bridge when the
  records trade places. `evidence_replay` rechecks both original records
  and proves that omitting a retained bridge leaves insufficient evidence.
- `agreement_binding` applies to two correctly framed openings of the
  agreed head from the same starting index. Their initial commitments
  and claims coincide or two distinct evaluated step frames collide.
  This result gives no signature coverage for missing records.

Run the [native fixture driver](lean/crypto/CheckBridge.lean) and
[Python comparison](model/test_bridge.py) through `make -C security crypto`
or run just the bridge cases from the repository root.

```sh
(cd security/lean/crypto && lake build checkBridge)
python3 -B security/model/test_bridge.py
```

The driver accepts only the exact context, document and signature
queries that Python verified under the public example key. Lean derives
the root identifier, genesis and endpoint commitments and hashes every
bridge step with the OpenSSL adapter. The checks compare all 28 intervals,
both argument orders for signed pairs, a 2,048-entry opening and malformed
inputs. They compare saved conflict tuples byte for byte with a reopened
SQLite reader, then replay them with and without the bridge. The fixture
verifier is for public tests only. The [native reader](HISTORY.md) runs
the same rules on Lean v3 verification. Durable reader state remains
separate.

## An accepted history

[What an accepted history proves](ACCEPTED.md) composes the v3 extraction
theorem with the history frames, the [reader](READER.md) and the
[publisher](PUBLISHER.md). Start with its table of three readers.

- [`Policy.lean`](lean/Cylor/Policy.lean) states the publication policy
  `OnChain` and its negation `Violation`. `context_inj` recovers the
  application, index and predecessor from a signed revision 2 context.
  `anchored` turns a second opening of a signed commitment into equal
  claims or a step frame collision.
- [`PublisherTrace.lean`](lean/Cylor/PublisherTrace.lean) derives the
  signing log of a publisher run. `trace` shows its XMSS calls are an
  allocator trace. `on_chain` proves the policy for every command stream.
  `ledger_entered` proves the converse: every committed row names an
  entry of that log.
- [`Accepted.lean`](lean/Cylor/Accepted.lean) holds the reader statements.
  `record_entered`, `checked_prefix`, `bridged_step` and `bridged_prefix`
  have one alternative: a forgery among the XMSS records of an accepted
  record's decoded signature. `hashed_journal` opens the head with the
  claims from accepted records and accepted bridges. `hashed_on_ledger`
  and `published` compare those claims with the
  signer's ledger and add a step frame collision. `hashed_or_cause` adds
  a policy violation. `published_entries` places each verified record
  against the row at its own index, the newest included, and ties each
  claim below a verified record to an entry of the publisher's log.

No statement gives a reader a signature for a skipped document or a
prefix below an adopted head. The newest record is signed and need not be
committed. The work factors stay estimates. The proved inclusion of
events gives a [union bound](ACCEPTED.md#the-bound-that-follows) and no
number.

## From commands to an honest signer

For one root and trusted profile, `Cylor.Signing.honest p m t` builds the
[`Honest` record](lean/Cylor/Scheme.lean) used in the authentication proof.
The signer supplies the material for that root and a finite command stream.
The proof derives the signing rules from execution starting at the initial state.

1. [Check requests](lean/Cylor/SigningTrace.lean) with `Signing.check`.
   Every reserve command must have a context and message whose lengths fit
   U64. A length error rejects the stream as a whole. The allocator decides
   which commands actually invoke XMSS.
2. [Compute the inputs](lean/Cylor/SigningInputs.lean) from the reservation.
   `pending` reads the current owner's reserved state before the call.
   `log_iff` links these arguments to the log. A child input contains the
   parent's disclosure and the descriptor at the child path. A message input
   uses the reserved request at the bottom level. `framing` proves the checked
   reader recovers the fields. `packed` locates the public key at byte
   `64 + 132 * block` in the slot descriptor and bounds the leaf.
3. [Build the signer](lean/Cylor/TraceSigner.lean). Each slot, block and
   leaf triple occurs at most once. `signed_iff` proves that lookup by path
   and digit preserves every logged input. Interruptions before XMSS leave
   a gap. Interruptions after entry into XMSS leave a signed input even
   when the caller receives nothing. A cached resend adds no input.
4. [Apply extraction](lean/Cylor/TraceAuthentication.lean).
   `Signing.extract_located` yields the matching bottom call at the verified
   address, with its exact disclosure and full depth, or a forgery in one
   of the signature's own records. `Signing.address_located` assumes this
   signature holds none. `Signing.unforgeable_located` uses freshness
   against all calls, including lost results. The older `Signing.extract`,
   `address_authentic` and `unforgeable` state only that a forgery exists.
   These theorems say nothing about successful delivery or publication.

### Assumptions at the implementation boundary

- `Material` supplies the instance value, chain values, ordered public keys
  and the root hash function. Keep unreleased chain values inside the signer.
  The public descriptor contains only the endpoint and the public keys.
  Lean assembles the descriptors, public key and root frame and checks
  their sizes. A concrete signer must supply material from the
  [checked derivations](#native-digests-and-v3-derivations), keep the chain
  values consistent and match each public key to its private key.
- The trusted profile fixes width and leaves per key on both sides. A real
  verifier must parse the trusted key and records, validate identifiers and
  lengths, select the proper descriptor block, check the expected leaf in
  XMSS and validate the disclosure chain. The reduction leaves `keyOf`,
  `xverify` and `chainOk` as parameters. It supplies no proof of XMSS security.
- A backend must invoke XMSS only with the reserved arguments and keep
  the resulting records intact. It must meet the [storage and ownership
  assumptions](ALLOCATOR.md#what-storage-and-the-signer-must-supply) across
  crashes, restores and owner changes. The trace is an observation for the
  proof. There is no requirement to persist the full log.

### Run the rollover example

Run `make -C security lean` from the repository root. The
[driver](lean/CheckSigner.lean) compares arguments before each call with
the completed log. The [Python check](model/test_signer.py) compares each
address, block, leaf and framed input with the independent signer using
synthetic public material.

In profile `0x12`, the first parent call loses its result. The signer opens
child 1, loses position (1, 0) before invocation and (1, 1) after invocation,
crosses the block boundary at (1, 1024), and rolls into child 2. An echo
verifier accepts the first message there and rejects a changed context,
message or child descriptor. Profile `0x00` exercises exhaustion of a partially
used key and `0x22` exercises a nested certificate. These checks isolate
the signing logic from cryptographic computation.

## The argument

```
someone forges a Cylor signature
  =>  they forged a signature under one XMSS key of the signer     step 1  proved here (Lean)
  =>  compare with one-key XMSS games                            conditional on joint seed replacement
  ?   reduce those games to hash properties                      step 2  conditional classical proof
  ?   quantify the hash properties                                step 3  ideal models
```

Lean checks step 1 and the sequential signing argument. An alternative
to steps 2 and 3 is to [bound the single-key game directly](XMSS-BOUND.md)
in the random oracle model. The [one-key sources](BOUNDS.md#what-the-one-key-sources-give) and
[remaining obligations](BOUNDS.md#what-is-missing-between-one-xmss-key-and-a-root)
explain why the rest gives no numerical level.

## Step 1: what is proved here

The statement, from [`lean/Cylor/Unforgeable.lean`](lean/Cylor/Unforgeable.lean):

```lean
theorem unforgeable_located (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)   -- the verifier says yes
    (fresh : ∀ P i, ¬ Issued H P i ctx M)                            -- the signer never signed it
    : ForgedIn S H [] cs m ctx M                                     -- then one of its records is forged
```

In words: take any signature the verifier of spec §5 accepts, for a context and message the
signer never signed. Then one of its records is a valid XMSS signature, under a key of a
slot the signer opened, on bytes that slot never signed.

The older `unforgeable` concludes `XmssForgery S H`, which only says that such a signature
exists somewhere. For a working scheme that is always true, since the key owner could
compute one. `ForgedIn` names a record of the accepted signature and is false for
everything the signer produced (`ForgedIn.absent`). Use the located theorems.

The theorem is plain logic about byte strings. It applies even when a
quantum algorithm produced them. The [reduction](REDUCTION.md)
simulates the signer's answers and public hash access for both classes.

The [trace construction](#from-commands-to-an-honest-signer) proves both
rules required by `Honest`.

1. A position signs at most one input. The [allocator](ALLOCATOR.md) also
   rules out a second invocation on identical input, as required by §6.
2. That input is either the certificate of the position's own child slot, or a message
   record.

What the proof never uses:

| Not used | Consequence |
|---|---|
| Any property of the root identifier `R` | The implication holds under one pinned public key for any `R`. |
| The disclosure chain (`chainOk` is arbitrary) | The implication holds even if this check always succeeds. The seed replacement game includes all disclosed values. |
| The number of layers | A signature with too few or too many records gains nothing. |

Also proved, same folder:

| Theorem | Says |
|---|---|
| `address_located` | If no record of the accepted signature is forged, the address tuple the verifier returns is where the signer signed. |
| `F_inj`, `msgInput_inj`, `label_ne` | The framing `F` reads back one way only. A certificate is never a message record. |
| `kdfInfo_inj` | Different (label, slot, block) give different HKDF inputs. That the derived seeds look independent is a separate, unproved hypothesis. |
| `leaf_inj`, `packing_ok` | One position, one XMSS leaf, for all 16 slot widths. |
| `non_malleable` | If XMSS signatures cannot be re-made, a Cylor signature cannot be altered into another valid one. |

[Reduction.accepted](lean/Cylor/Reduction.lean) carries this result to a
sequential signing oracle. The [probability argument](REDUCTION.md#inequalities-and-budgets)
charges one joint replacement advantage plus a forgery bound per block
key, including unused blocks. It leaves the [concrete hypotheses](BOUNDS.md#what-is-missing-between-one-xmss-key-and-a-root)
open.

Two more checks on step 1:

- **The model is the spec.** [`model/cylor.py`](model/cylor.py) is a second, runnable
  reading of the spec, written from the text alone. It reproduces the §9 test vector byte
  for byte. [`model/check.py`](model/check.py) then attacks it: one flipped bit in each of
  the 28,137 signature bytes, 255 wrong profile bytes, records spliced between signatures,
  a certificate offered as a message record. All rejected.
- **A second reviewer.** A separate adversarial review, given only the spec and not these
  results, looked for a break in verification, framing, key derivation and state rules. It
  found none. Its observations are folded into the sections below.

## Steps 2 and 3: what is taken from the literature

The [one-key assessment](BOUNDS.md#what-the-one-key-sources-give) gives
the parameters and hypotheses of the classical XMSS reduction and its
RFC refinement. The [estimator comparison](BOUNDS.md#reconcile-the-old-estimator)
identifies the quantum random-oracle results used for individual terms,
the assumed constants and the indexed message-hash correction.
The [direct ideal-model proof](XMSS-BOUND.md#charging-b-once) uses a
theorem about finding collisions and a query hybrid. It bypasses
the estimator's sum of individual terms.

History worth knowing: the first tight XMSS proof (Hülsing, Rijneveld, Song, PKC 2016),
which RFC 8391 §9 relies on, had a flaw found in 2020. The [2023 proof](https://eprint.iacr.org/2023/408)
replaces it. No attack came out of the flaw.

## Numbers

Run `make -C security bounds` from the repository root. These selected
search scenarios give estimated log₂ hash trials or Grover iterations.

| Generic search scenario | Classical | Quantum |
|---|---|---|
| One target: second preimage of a chain value, tree node or message digest | 512 | 256 |
| One target: recover a seed from public values | 512 | 256 |
| A signed message of 1 MiB (long-message second preimage) | 500 | 249.5 |
| 2^64 signatures public: a digest matching any one of them | 448 | 224 |
| 2^40 roots in use: the seed of any one of them | 472 | 236 |
| *NIST category 5, for scale (AES-256 key search)* | *256* | *128* |

The many-target estimates assume usable pooled targets and large quantum
memory. [The old estimator](BOUNDS.md#reconcile-the-old-estimator) gives
a separate set of figures, including 248.23 log₂ quantum queries for a
single XMSS key. That is where an assumed sum reaches one. It supplies
neither an attack nor a proved probability bound.

## What a quantum computer does not help with

These observations about generic algorithms give no quantitative guarantee.

| Quantum tool | Scope |
|---|---|
| Shor's algorithm (factoring, discrete logs) | The scheme has no such structure. Only SHA-512, HMAC-SHA-512 and SHA3-512. |
| Collision search | A generic collision does not by itself supply a fresh XMSS record. The [two-opening game](ACCEPTED.md#two-chosen-openings-and-one-fixed-honest-opening) for a history does reduce to collision finding. |
| Signing queries in superposition | The signer is a classical device. Public hashes can still be evaluated coherently. |
| Many targets at once | Pooling depends on the input structure. Signature counts alone do not establish a speedup. |
| Parallel search | [Zalka](https://arxiv.org/abs/quant-ph/9711070) addresses unstructured search. This supplies no general cost bound for forging. |

## Conditions and open ends

1. **One position, one input.** Everything above assumes the signer keeps spec §6. If a
   bottom position signs several different messages, forging at that position gets cheap
   (`make bounds`; median, log2 of hash trials):

   | Messages signed at one position | Classical | Quantum | With 32-byte digests instead |
   |---|---|---|---|
   | 1, the rule is kept | 512 | 256 | 256 / 128 |
   | 2, both random | 128 | 64 | 59 / 29 |
   | 2, the second picked by the attacker among 4,096 | 71 | 36 | |
   | 3, random | 69 | 34 | 30 / 15 |
   | 4, random | 45 | 22 | 21 / 10 |

   Treat reuse as loss of the key. Deterministic reproduction of a child certificate
   in `check.py` checks a public fixture. Live signers must retransmit stored bytes
   without a second signing call.

2. **Hash assumptions.** Search costs for ideal functions do not give
   success bounds for SHA-512 or SHA3-512.

3. **Steps 2 and 3** need the [one-key hypotheses](BOUNDS.md#what-the-one-key-sources-give).
   The [reduction](REDUCTION.md) also charges for distinguishing
   fixed-salt extraction and joint expansion.

4. **Multiple roots.** [Count all exposed blocks](BOUNDS.md#workload-and-key-counts).
   A joint bound must allow the adversary to see all roots and evaluate the
   same hashes across them.

5. **Non-malleability is conditional.** `non_malleable` needs XMSS signatures to be
   impossible to re-make. No published proof states that for RFC 8391 XMSS; the 2023
   machine-checked proof leaves it out on purpose. Separately, the signer itself can hold
   two valid signatures on one message, at two positions.

6. **The parameter set is outside NIST's approved list.** SP 800-208 approves XMSS with
   24- and 32-byte digests only; its footnote 5 excludes the RFC 8391 SHA-512 sets. The
   32-byte sets are already rated category 5 (NIST IR 8547, Table 3). So 64-byte digests
   buy margin, not a higher official rating, at about 3.5 times the signature size.

7. **Cross-check against the RFC authors' code: run on 12 December 2026.** `make reference`
   downloads and compiles the XMSS reference implementation and checks the model's keys and
   signatures against it. The reference verifier accepted all 33 key, input and signature
   triples, 18 of them distinct signatures, and rejected each altered one. Its key generation
   and signer reproduced the model's public key and signature byte for byte.

8. **Operational evidence.** The [service tests](POSTGRES.md#what-the-checks-show)
   and [physical restores](RECOVERY.md) exercise §6 under a trusted
   supervisor. [Custody, host entropy, side channels, physical faults
   and deployment-specific recovery](ASSURANCE.md#what-a-deployment-would-still-have-to-establish)
   remain outside the guarantees.

## Notes for the spec

| Spec text | Finding |
|---|---|
| [§8 authenticity](../docs/cylor-xmss-spec.md#8-security-properties-and-limits) | The pinned-key argument above needs no collision assumption on `R`. Treating the identifier alone as a key commitment requires hash binding. Prediction of unreleased disclosures is a separate preimage question. |
| [History assurance](../docs/cylor-xmss-history.md#costs-and-assurance) | The [byte verifier](HISTORY.md#decisions-and-bytes) meets the [combined proof's](ACCEPTED.md) contract. Step and document collisions matter for binding. A bridge verifies no missing signature. |
| §6 state rules | The [allocation proof](ALLOCATOR.md) enforces at most one invocation for each parent and bottom position, including identical inputs. |
| §3: "An application signs its exact serialized document" | Keep it that way on the chain. If a transaction is first reduced to a short digest and the digest is signed, a forger needs only a collision in that outer hash: about 2^85 quantum in theory for 256 bits, 2^171 for 512 bits. A length cap on context plus message removes the 1 MiB row of the attack table. |
| Use on the chain (archive Q51) | A chain can miss a reservation consumed before publication. Recovery requires the signing authority’s rollback-protected allocation state. The seed and the latest visible position are insufficient. |
| Use on the chain (archive Q51) | Transaction identity should not cover signature bytes (see point 5). Verification work grows with the position, up to `d × b` link hashes, so it needs a meter. |

## Files

Read these:

| File | What it is |
|---|---|
| [`lean/Cylor/Scheme.lean`](lean/Cylor/Scheme.lean) | The verifier and the signer's two rules, about 110 lines. Compare with spec §5. |
| [`lean/Cylor/Unforgeable.lean`](lean/Cylor/Unforgeable.lean) | The theorem. |
| [`model/cylor.py`](model/cylor.py) | The scheme, runnable, in spec order. |
| [`model/history.py`](model/history.py) | Revision 2 commitments, signed records and comparison of two histories. |
| [An accepted history](ACCEPTED.md) | What a complete prefix, a bridge and an adopted head each prove about the signer. Lists proofs, hypotheses and estimates apart. |
| [Reader coverage](READER.md) | Signed prefix and checkpoint proofs, with compact and archive replays against SQLite. |
| [Atomic publication](PUBLISHER.md) | The executable Lean publisher, trace proofs and comparison with SQLite. |
| [Signatures on a chain](COMPACT.md) | Sending a signature without the parent certificates a chain already holds: the rules, the proofs, the comparison with Python and the cost. |
| [History on real signatures](HISTORY.md) | The native publisher and reader over `V3.verify` and the v3 signer. Says which proven rule each branch runs. |
| [Local process recovery](LOCAL.md) | The Lean test store and its comparison with SQLite (`make recovery`). |
| [The signing service on PostgreSQL 17](POSTGRES.md) | The backend contract on a real database: setup, ownership transfer, recovery, retirement and what `make postgres` checks. |
| [Deployment model for a disposable pilot](DEPLOYMENT.md) | One workload, custody of the signing state and an operator checklist for recovery and retirement. |
| [Moving readers to a new root](SUCCESSION.md) | Scheduled and emergency pin changes, durable reader decisions and separate histories (`make succession-check`). |
| [Document history pilot](PILOT.md) | Client v1, lost delivery, two recovered checkpoints, root changes and an offline audit (`make pilot`). |
| [What the PostgreSQL service costs](POSTGRES-BENCHMARK.md) | Signing, publication, audit and bridge costs on PostgreSQL 17, with per-process peaks and database growth (`make bench-postgres`). |
| [What the reference costs](BENCHMARK.md) | Time, memory and storage of signing, verifying and histories by profile, with the raw samples (`make bench-quick`). |
| [Size a v3 root](SIZING.md) | Check all 256 profiles against workload and resource limits on the test store or [PostgreSQL 17](SIZING.md#size-the-postgresql-service) (`make sizing-check`). |
| [Choose a v3 profile](DEFAULTS.md) | Six signing workloads, capacity allowances and rollover pauses (`make defaults-check`). |
| [`model/history_store.py`](model/history_store.py) | The reader and publisher with local SQLite recovery. |
| [`model/test_history.py`](model/test_history.py) | The history vector and regression tests. Run `make history` from this directory. |
| [`lean/Cylor/History.lean`](lean/Cylor/History.lean) | The history and document binding theorems. |

Plumbing:

| File | What it is |
|---|---|
| `lean/Cylor/Encoding.lean`, `Derivation.lean`, `Packing.lean`, `Strong.lean`, `Sanity.lean` | Framing, key-derivation and packing lemmas, non-malleability, self-checks. |
| `lean/Cylor/Policy.lean`, `PublisherTrace.lean`, `Accepted.lean` | The publication policy, the publisher's signing log and the accepted-history theorems. |
| `model/check.py`, `model/bounds.py`, `model/exposure.py`, `model/test_bounds.py` | Test battery and [bounds assessment](BOUNDS.md). |
| `lean/Cylor/Reduction.lean`, `model/reduction.py`, `model/test_reduction.py` | [Sequential signing, extraction and resource counts](REDUCTION.md). |
| `lean/Cylor/WotsFreshness.lean` | [WOTS+ digits, addresses and matching chain suffixes](XMSS-BOUND.md#what-the-verifier-forces). |
| `model/reference_check.c`, `Makefile` | Cross-check against the RFC authors' code (`make reference`). |
| `lean/Cylor/Compact.lean`, `lean/crypto/CheckCompact.lean`, `model/chain.py`, `model/test_compact.py` | The chain transport, its native driver, the Python model of the chain's state and their comparison (`make compact`). |
| `lean/Cylor/SharedCertificate.lean`, `lean/Cylor/CertificatePrefix.lean` | [What a shared certificate binds](COMPACT.md#when-two-signatures-share-a-certificate) and [when a shared path gives identical bytes](COMPACT.md#when-a-shared-path-gives-the-same-bytes). |
| `lean/Cylor/Failure.lean` | A digest provider that can fail: the verifier, a step and a replay fail or return what they return without the failure. |
| `lean/Cylor/ReaderFailure.lean` | [Digest failures in comparison, delivery and restart](READER.md#when-a-digest-call-fails), including the exact call at which a run stops. |
| `lean/Cylor/SigningFailure.lean` | [Reserved signing](SIGNER.md#when-a-digest-call-fails), [admission and row construction](PUBLISHER.md#when-a-digest-call-fails) fail or give the exact result of the run without failures. |
| `lean/Cylor/ActionIndex.lean`, `lean/Cylor/OrderedActions.lean`, `lean/BenchCheckpoints.lean` | Persistent ordered action indexes, bounds, equivalence to the hash rules and the opt-in checkpoint benchmark. |
| `lean/Cylor/Actions.lean`, `lean/Cylor/ActionEquivalence.lean`, `lean/Cylor/ClassifiedActions.lean`, `lean/crypto/CheckActions.lean`, `model/actions.py`, `model/test_actions.py` | The application rule over the chain transport, its proof and comparison with Python (`make crypto`). |
| `model/cylor256.py`, `compact.py`, `test_profile256.py`, `bounds256.py` | A candidate 256-bit profile, not adopted, and its byte counts next to version 3 (`make profile256`). See [the assessment](../docs/cylor-xmss-256.md). |
