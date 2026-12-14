# Rebuilding Cylor v3 public material

[Setup.lean](lean/Cylor/Setup.lean) implements [v3 §4](../docs/cylor-xmss-spec.md#4-key-generation-and-disclosures).
For one checked `Wire.Profile` and a 64-byte master seed, call
`V3.Instance.derive` with the hash provider. Keep the resulting instance
secret. It contains the HKDF extraction result and the public identifier
`N` for that profile.

- `inst.root hashes` returns the canonical public key bytes and their
  identifier `R`. The empty slot alone determines this result. A failed
  encoding returns `none`. Provider errors propagate separately.
- `inst.setup hashes slot` builds the descriptor at a checked `V3.Slot`.
  Use `V3.childSlot? parent i` to append one position or `V3.slot?` to
  check a complete slot address. Encode the result with
  `(Wire.descriptor p).encode`. Ancestors and siblings need no setup.
- `V3.select? p descriptor i` checks the descriptor and logical position
  before selecting a block, leaf and public key. A verifier must still
  authenticate the descriptor starting from its pinned root.
- `inst.disclose hashes slot i` walks from the tail to `z[i+1]` for an
  in-range digit. Use the **parent** slot for the disclosure accompanying
  a child descriptor. Treat unpublished preimages as secret.

None of these calls reserves a position, signs, activates a child or
recreates a certificate. Only the [state authority](BACKEND.md) can
authorize signing. On restart, recover the current allocation boundary
and reuse the exact committed certificate bytes. Follow the
[§6 recovery rules](../docs/cylor-xmss-spec.md#6-state-rollover-and-failures)
if either is missing.

## Proofs and working set

For deterministic hashes, the [audit](lean/ProofAudit.lean) checks the
following properties across all v3 profiles. Applying them to a native
run assumes the [digest provider and toolchain](README.md#what-the-executable-trusts)
behave as specified.

- [`blockInfo_inj`](lean/Cylor/Seeds.lean) applies the framing and address
  proofs to the HKDF input bytes. Within a profile, equality requires
  the same label, slot and block. The theorem concerns inputs only.
- [`buildRoot_eq`](lean/Cylor/Merkle.lean) and [`deriveKey_eq`](lean/Cylor/Xmss.lean)
  identify each computed key with the key of the full XMSS signing cache.
  Both traverse every physical leaf, including all 1,024 leaves for a
  512-position slot.
- `setup_valid` and `setup_select` give the exact descriptor layout and
  the corresponding cached key at block `i / 2^h` with leaf `i % 2^h`.
  `select_iff` excludes unused positions. `setup_disclosure` proves that
  hashing the disclosure `i+1` times reaches this descriptor's endpoint.
  `root_correct` recovers the profile, instance identifier and root
  descriptor by decoding the same bytes used to compute `R`.
- [`instance_collision`](lean/Cylor/SharedCertificate.lean) compares two
  such decoded keys from different master seeds. If their instance
  identifiers agree, either HKDF-Extract gave the same key or the
  `instance` expansions under different keys gave the same output.
  This distinction matters for [shared certificates](COMPACT.md#when-two-signatures-share-a-certificate).

Setup processes one block at a time. The default depth-first traversal retains
at most one completed left digest per level (at most 20 levels), plus
one leaf's WOTS+ and L-tree workspace. The descriptor holds one endpoint
and at most 32 public keys, at most 4,288 encoded bytes. Chain walks
retain the current digest. These are algorithmic bounds, excluding Lean
object overhead and provider buffers. The separate [signing cache](XMSS.md)
keeps all nodes for authentication paths. With [`--parallel`](REFERENCE.md#building-trees-in-parallel)
each of four workers has its own subtree workspace. Two more levels of
joins complete the block. The number and order of blocks stay the same.

## When a digest call fails

If each digest call either fails or returns the modelled digest, key setup
fails as a whole or returns exactly the result of the run without failures.
[Lean proves](lean/Cylor/Failure.lean) this for every profile and seed.

| Operation | What must agree on success |
|---|---|
| `Instance.derive` | The extracted secret and the instance identifier `N` |
| `Instance.setup` | The chain endpoint and every block key in order |
| `Instance.root` | The complete public key bytes and their identifier `R` |
| `Xmss.generate` | The full cached block, including its seeds and every tree node |

Each operation has three theorems. For example, `root_failing` allows
failure to depend on the input. The outer `none` means provider failure.
The inner option belongs to encoding, which `root_correct` shows succeeds.
`root_throwing` allows the outcome to depend on the state of the provider,
including all earlier calls. From any state the run raises an error or
returns the same root. `root_failAt` numbers both kinds of digest call
together from zero. If call `n` alone fails, the run fails exactly when
the ordinary run makes more than `n` calls. Otherwise even the count agrees.

The [provider relation](lean/Cylor/Crypto.lean) passes through HMAC,
HKDF extraction and `expand64`, the [seed derivations](lean/Cylor/Seeds.lean),
the [disclosure walks](lean/Cylor/Disclosure.lean), WOTS+ and
[both tree builders](lean/Cylor/Merkle.lean). `mapM_related` carries it
through the block lists of both `setup` and
[`slotKeys`](lean/Cylor/SigningKeys.lean). General HKDF expansion lies
outside this result because v3 takes only the first block.

**Trust boundary.** The stateful result applies to `IO`.
[`openSSL_answers`](lean/crypto/CylorOpenSSL.lean) assumes each foreign
call raises an error or returns the modelled bytes. A wrong 64-byte
digest could change a key because the length check cannot detect it.
The [native binding, OpenSSL, compiler and runtime](README.md#what-the-executable-trusts)
remain trusted. The result concerns the value returned to the caller.
The caller controls storage and publication and must stop on error.

## Reproduce the comparison

Run `make -C security check` with the [native dependencies](README.md#native-digests-and-v3-derivations).
For just the [setup comparison](model/test_setup.py), run the following
from the repository root.

```sh
(cd security/lean/crypto && lake build checkCrypto)
python3 -B security/model/test_setup.py -v
```

The [native driver](lean/crypto/CheckCrypto.lean) and [Python model](model/cylor.py)
each start from the [public §9 seed](../docs/cylor-xmss-spec.md#9-reproducibility-checks)
`00 01 … 3f`. Both generate all Merkle roots. The tests compare the three
complete public keys and identifiers, pin the published `0x22` identifier,
and compare the descriptors at `(0)`, `(0,0)` and the new child `(0,1)`.
They check the block number, leaf, key bytes and disclosure at 17
positions across these six slots. Positions 1,023 and 1,024 select
`(0,1023)` and `(1,0)` in the same slot. Positions 512 and 1,023 are
rejected under `0x00`. The old bottom endpoint fails at the new address.

For `0x00`, the [test provider](lean/crypto/TestHashes.lean) fails one
call once. The counter advances before the error, so a retry would get
an answer. The first call (0), the first Merkle join (13,616) and the
final hash of the public key (6,707,720) each give an error and no output
bytes. At 6,707,721 the key and identifier match the ordinary run and
Python. Only the last two cases add a full tree traversal each.

## Observed setup costs

Each row measures one fresh native process on Linux x86-64, Intel Core
Ultra 7 265K, Lean 4.15.0 and OpenSSL 3.5.5. Wall time and peak resident
memory include process startup, seed derivation, slot generation and
output. Root runs also compute `R` and check the key round trip. The
measurements exclude Python, the build and the separate position checks.

| Profile | Slot | Full height-10 trees | Encoded key or descriptor | Wall time | Peak RSS |
|---|---|---:|---:|---:|---:|
| `0x00` | Root, 512 positions | 1 | 265 B | 5.49 s | 15,948 KiB |
| `0x01` | Root, 1,024 positions | 1 | 265 B | 5.63 s | 15,984 KiB |
| `0x22` | Root, 2,048 positions | 2 | 397 B | 11.16 s | 15,940 KiB |
| `0x22` | `(0)` | 2 | 328 B | 11.00 s | 15,788 KiB |
| `0x22` | `(0,0)` | 2 | 328 B | 11.36 s | 15,760 KiB |
| `0x22` | `(0,1)` | 2 | 328 B | 11.35 s | 15,972 KiB |

These are single observations. The [benchmark](BENCHMARK.md#one-tree-of-height-16-or-20)
has root generation for one whole height-16 tree and one whole height-20
tree. To repeat with GNU time after building the driver,
run from the repository root. The first argument after `setup` is the
decimal profile byte, followed by any slot digits. Root output appends
the 64-byte identifier to the key.

```sh
cd security
mkdir -p .build
python3 - <<'PY' > .build/public-seed
import sys
sys.stdout.buffer.write(b"64\n" + bytes(range(64)))
PY
measure_setup() {
  /usr/bin/time -f '%e seconds %M KiB peak RSS' lean/crypto/.lake/build/bin/checkCrypto setup "$@" \
    < .build/public-seed > /dev/null
}
measure_setup 0
measure_setup 1
measure_setup 34
measure_setup 34 0
measure_setup 34 0 0
measure_setup 34 0 1
```
