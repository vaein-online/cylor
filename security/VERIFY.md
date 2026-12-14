# Verifying v3 signature bytes offline

```sh
make -C security crypto                      # builds the Lean driver, runs the native checks
python3 security/model/verify_example.py
```

```
valid 0 0 0;10458;4
invalid;10548;3
```

Python signs the [§9 vector](../docs/cylor-xmss-spec.md#9-reproducibility-checks).
The native Lean verifier reads the 397 key bytes, the context, the message
and the 28,137 signature bytes. Line one says: valid, at address `(0,0,0)`,
after 10,458 SHA-512 calls and 4 SHA3-512 calls. Line two is the same
signature under another context. Both certificates pass, the message record
fails XMSS, and its chain is never walked.

## What you write

```lean
import CylorOpenSSL
import Cylor.Verify
open Cylor Cylor.Crypto

def report (key context message signature : Bytes) : IO Unit := do
  match ← V3.verify openSSL key context message signature with
  | some address => IO.println s!"valid at {address}"
  | none => IO.println "invalid"
```

- `key` is the application's pinned copy of the public key. The profile
  comes from these bytes and from nowhere else.
- `context` and `message` are the exact bytes the application expects.
- `some address` lists the digits from the root to the message position.
  `none` is the verdict `invalid`.
- A failed digest call raises an `IO` error. It is never a verdict, and it
  never changes one ([proved below](#what-lean-proves)).
- `Wire.ofArray` turns a `ByteArray` into `Bytes`.

## What it checks, in order

[Verify.lean](lean/Cylor/Verify.lean) follows
[v3 §5](../docs/cylor-xmss-spec.md#verify). The first three rows need no digest.

| §5 step | Check | Code |
|---|---|---|
| 1 | Key: version 3, exact length for its profile, the XMSS identifier of every root key | `TrustedKey.decode` |
| 1, 2 | Signature: first byte equals the key's profile, exact total length, `d − 1` child records, one message record, nothing after | `Wire.signature` |
| 2, 3 | Every record: digit below `b`, leaf number equal to `i mod s`, embedded descriptor of the exact size with the right identifiers | `childRecord`, `messageRecord` |
| 1 | Context and message lengths fit a `U64`. `R` is the SHA3-512 identifier of the key bytes as received | `verify` |
| 3 | Key `i / s` of the current descriptor verifies the rebuilt child or message input at leaf `i mod s` | `verifyLevel`, `Xmss.verify` |
| 4 | `i + 1` links from the disclosure give the endpoint in the current descriptor | `verifyDisclosure` |
| 5 | Adopt the child descriptor and append `i`. After the message record, return the address | `verifyRecords` |

The XMSS check and the chain walk run once per level, XMSS first. The
layout of all records is checked before the first digest, which is earlier
than §5 asks and gives the same verdicts.

## What Lean proves

The [audit](lean/ProofAudit.lean) checks the following results for every
profile. The acceptance results use deterministic digest functions. The
ordering and failure results also cover providers that can fail.

**Honest releases verify at the reserved address.** Start the signer with
one instance and its generated public key. For each consumed return, the
host supplies the header from that instance's frame followed by the exact
bytes from `Xmss.signReserved` on that input and reservation. Restarts load
the current branch for the same root. Under these conditions,
[`Instance.verify_release`](lean/Cylor/HonestRelease.lean) proves that
when the signer releases `bytes` for request `req` with reserved plan `pl`,

```lean
V3.verify hashes root.bytes req.context req.message bytes = some pl.address
```

`Instance.verify_run` locates each such release in a run and identifies
the request that supplied the context and document. The proof derives
acceptance from [the returned records](lean/Cylor/HonestRecords.lean) and
the [active branch invariant](SIGNER.md#how-cached-certificates-verify).
It needs no assumption that the bytes decode or pass verification.

**`verify_iff`: accepted bytes are accepted records.** The bytes verify at
`address` exactly when

- the key decodes to a profile `p`, an instance value `N` and a root descriptor `D`,
- the signature decodes under `p` to child records `cs` and a message record `m`,
- [`verifyFrom`](lean/Cylor/Scheme.lean) `(scheme hashes p N) R D [] cs m context message` is true, and
- `address` is the list of the records' positions.

`scheme` gives each parameter of the typed verifier a concrete value:

| Parameter | Value |
|---|---|
| `XPk`, `XSig` | The wire bytes of one XMSS key and one XMSS signature |
| `b`, `s` | `p.width` and `2 ^ height p.width` |
| `xverify` | [`Xmss.verify`](XMSS.md), RFC 8391 verification at the expected leaf |
| `keyOf D t` | Key number `t` of the decoded descriptor bytes `D` |
| `chainOk D P i r` | `i < b`, and `i + 1` links from `r` under `Link(P, ·)` give the endpoint in `D` |

**`chainOk_iff`: disclosure checking.** States the last row as an
equivalence with the [link walk](lean/Cylor/Disclosure.lean).

**`verify_authentic`: the address is authentic.** Pin the key bytes
`Signing.publicKey p mat` of a signer and take any signing trace `t`. If
the bytes verify at `address`, then one of two things holds.

- The signer entered XMSS for exactly this context and message at exactly
  `address`, and `address` has `p.depth` digits.
- One record of this very signature is a forgery (`ForgedIn`): `Xmss.verify`
  accepts it under a key in a descriptor of a slot the signer opened, on an
  input that this slot never passed to XMSS.

This is [`Signing.extract_located`](lean/Cylor/TraceAuthentication.lean)
applied to `scheme` through `verify_iff`.

**`verify_certified`: the certificates carry what the signer signed.**
Under the same pinned key: if the bytes verify, each parent certificate
in them names a child invocation in the signer's log at the path it
opens, and carries the signer's own disclosure and descriptor for that
child. Otherwise one record of this very signature is a forgery. The
certificate's XMSS signature bytes are not compared with what the signer
released. This is
`Signing.certified_located`: the induction of `extract_located`, with
the result kept for every level.

**`xmss_first`, `chain_after_xmss`: XMSS before the chain.** Take a
provider whose SHA3-512 always fails. If the XMSS check of a level answers
false, the level answers false: it asked for no link. If the check answers
true, the level fails: it asked for one.

**`verify_failing`, `verify_failAt`: a failed digest call never changes
the verdict.**

```lean
verify flaky key ctx M sig = none ∨
  verify flaky key ctx M sig = some (verify hashes key ctx M sig)
```

`flaky` fails on some inputs and answers as `hashes` does on all others.
The outer `none` is the failure. So the verifier fails, or it returns
exactly the verdict of the run without failures: the same address, or the
same `invalid`. A refusal never comes from a failure.
[Failure.lean](lean/Cylor/Failure.lean) shows it for three providers:

| Result | Provider | The run |
|---|---|---|
| `verify_failing` | Fails or answers, depending on the input. | Fails, or returns the verdict of the run without failures. |
| `verify_throwing` | Has a state and errors, which is what `IO` is. Whether a call fails may depend on every call before it. | From every state: ends in an error, or returns that verdict. |
| `verify_failAt` | Fails its call number `n` and no other. | Fails exactly when the run without failures makes more than `n` calls. Otherwise returns that verdict and that number of calls. |

The third row says that a failed call is never passed over. The
[chain transport](COMPACT.md#what-lean-proves) has the same three results
for a step and for a whole replay.

The verifier is written once, for any monad. `verify_related` says that it
keeps every relation between two providers that `pure` and `bind` keep.
One lemma per definition carries this from the provider up: the root
identifier, the XMSS message hash, the WOTS+ chains, the L-tree, the
Merkle path, the disclosure links and the loop over records. Each row of
the table is one choice of the relation.

## Where the proof stops

- **Digests are functions.** The theorems on accepted bytes take pure
  digest functions. The executable runs the same definition of `verify`
  with OpenSSL in `IO`. `verify_throwing` relates the two runs: if every
  call of the provider ends in an error or returns the modelled digest,
  the `IO` run ends in an error or returns the verdict of the pure run.
  That each successful foreign call computes the modelled function is an
  [assumption](README.md#what-the-executable-trusts), together with the
  compiler, the runtime and the C binding. `openSSL_answers` shows that
  nothing else is assumed of the provider.
- **A wrong digest is not a failure.** A provider that answers with a
  wrong digest can change a verdict. No result here limits that: the
  verifier has one provider and nothing to compare its answers with.
- **No hardness.** `ForgedIn` names an event. Nothing here says it is
  hard to produce, and no security level follows.
- **The signer supplies the trace.** [`material_root` and `material_desc`](lean/Cylor/SigningKeys.lean)
  connect setup to `Signing.Material`. [`observed` and `machine_log`](SIGNER.md#what-lean-proves)
  relate the signer's requested calls and framed inputs to the trace.
  The IO driver must perform those calls with those arguments and the
  store must enforce the [authority contract](BACKEND.md).
- **Lists of bytes.** The proofs read inputs as `List (Fin 256)`. The
  driver converts with `Wire.ofArray`, the proved inverse of `toArray`.
- **Order of work.** The two ordering results cover one level. For a
  whole run, the comparison below counts digest calls.
- **Out of scope.** Timing side channels, replay of a copied signature and
  limits on the caller's input sizes.

## What the comparison with Python covers

[test_verify.py](model/test_verify.py) sends every case to
[`cylor.verify`](model/cylor.py) and to the native Lean verifier. Both must
give the expected address or `invalid`.

| Run | Cases | Wall time, 20 cores |
|---|---:|---:|
| `make -C security crypto` | 2,885 | 11 s |
| `make -C security verify-corpus` | 29,727 | 50 s |

The second run is part of `make -C security check`. CI runs the first.

- **Published vector.** `R`, the SHA-512 of the signature and both lengths
  are pinned. It verifies at `(0,0,0)`.
- **Honest signatures.** Positions 1,023 and 1,024 of one slot, the next
  bottom slot, empty and 70,144-byte messages, and profile `0x00`. The full
  run adds `(1,0,5)`, `(2047,2047,2047)` and profile `0x13`.
- **XMSS heights 16 and 20.** Six signatures in five profiles, with one and
  two keys per slot and one and two layers. Each key has one WOTS+ key and
  made-up sibling digests, so no tree is built. The full run adds a
  position past 2^20.
- **Out-of-order receipts.** Latest first, with gaps and one repeat, in one
  process. Then each one alone in a fresh process.
- **Wrong context or message.** Changed, empty, shortened, extended, and
  the same bytes split differently between the two fields.
- **Profile substitutions.** All 255 other bytes in the signature, in the
  key, and in both. A `0x00` key and signature relabelled `0x01` keep every
  length and fail XMSS at the root.
- **Malformed lengths.** Truncated, extended, missing and extra records.
  Keys of a wrong length or version. Lean computes no digest for these.
- **Field mismatches.** Digit against leaf number, a digit out of range,
  the key of the other block, a wrong XMSS identifier in each descriptor, a
  descriptor of another slot, a certificate offered as a message record,
  certificates in the wrong order and records glued from several signatures.
- **Real keys on wrong fields.** The model's own keys sign records that
  are wrong in one field: another leaf, the other block's key, a child
  input offered as a message and the reverse. Both verifiers reject.
- **Disclosures.** Four message records and one certificate carry a valid
  XMSS signature from the real key on a wrong disclosure. Both verifiers
  reject. Lean's SHA3-512 count shows that it walked the chain first.
- **Changed bytes.** One flipped bit in each of the 397 key bytes. One
  flipped bit in each byte outside the XMSS hash values and in one byte of
  each value. The full run flips one bit in each of the 28,137 signature
  bytes.
- **Order of work.** With a bad XMSS signature at each level of
  `(0,0,2047)`, Lean computes 0, 1 and 2 of the 2,050 links. The full run
  does the same at `(2047,2047,2047)`: 0, 2,048 and 4,096 of 6,144.
- **Provider failure.** With OpenSSL's null provider, a well-formed case is
  an error and a malformed signature is still `invalid`. One failing call
  at a chosen place is tried in the
  [transport's comparison](COMPACT.md#what-the-comparison-with-python-covers),
  where a step runs this verifier.

Lean's digest counts for every honest signature equal the counts the
algorithm predicts: one SHA3-512 call for `R` and `i + 1` per level, and
`1 + 3 × Σ(15 − digit) + 4 × 130 + 4h` SHA-512 calls per XMSS record.

## Observed cost

One fresh native process per row, on the machine of the
[setup measurements](SETUP.md#observed-setup-costs). Time per signature
comes from 200 verifications in one process. These are single observations.

| Signature | SHA-512 | SHA3-512 | Per signature | Fresh process | Peak RSS |
|---|---:|---:|---:|---:|---:|
| `(0,0,0)`, 4-byte message | 10,458 | 4 | 9.6 ms | 17 ms | 16,752 KiB |
| `(2047,2047,2047)`, 4-byte message | 10,188 | 6,145 | 30.8 ms | 41 ms | 17,120 KiB |
| `(0,0,5)`, 1 MiB message | 10,323 | 9 | 51.0 ms | 68 ms | 50,224 KiB |

## Plumbing

- The [driver](lean/crypto/CheckVerify.lean) takes the number of cases as
  its argument. A case is four fields on standard input: key, context,
  message, signature. A field is a decimal byte count on a line, then the
  raw bytes. Each answer line is `valid` and the digits, or `invalid`, then
  the SHA-512 and SHA3-512 call counts, separated by `;`.
- `make -C security crypto` needs the
  [native dependencies](README.md#native-digests-and-v3-derivations).
  `make -C security lean` checks the proofs alone.
