# Single-tree XMSS in Lean

[Merkle.lean](lean/Cylor/Merkle.lean) and [Xmss.lean](lean/Cylor/Xmss.lean)
implement one block of [Cylor v3 §§3–5](../docs/cylor-xmss-spec.md#3-canonical-encodings-and-primitives).
XMSS uses just one foreign cryptographic operation, SHA-512. The Python model
and C reference run separately as checks.

## Using a block

1. Call `V3.extract` with the master seed. Pass the resulting PRK, checked
   slot and block number to `Xmss.generate`. It derives the three seeds
   with [the v3 labels](lean/Cylor/Seeds.lean) and caches the full binary
   tree, including any unused leaves. This takes `2^(h+1) − 1` public
   node digests plus runtime overhead per retained block. Serialize
   `block.publicKey` through `(Wire.xmssKey p).encode`.
2. Only after durable reservation, call `Xmss.signReserved` with the
   current allocator state, owner epoch and the exact framed child or
   message input. It checks the reserved slot, position and block, then
   obtains the physical leaf `q` from the remainder. It returns the
   encoded XMSS signature. Treat `none` or a provider failure as a failed
   call and leave the reservation consumed.
3. For `Xmss.verify`, pass the pinned profile, encoded block key, expected
   physical leaf, framed input and encoded signature. The surrounding
   verifier must check the logical position against the slot width and
   select the corresponding block before this call. Check the disclosure
   only after success. Invalid records return false. Digest failures
   propagate as provider errors.

[WOTS+](lean/Cylor/Wots.lean) uses the reference domain-4 key expansion.
The [RFC 8391 tree operations](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.4)
use addresses `(0,0,0,1,q,k,j,s)` for L-trees and `(0,0,0,2,0,k,j,s)`
for Merkle nodes. Here `k` is the child height, `j` the parent index
and `s` selects the key or either mask. Unpaired L-tree nodes carry
forward unchanged. The [randomizer and message digest](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.9)
encode `q` in 32 and 64 bytes respectively. On the wire the index is
four bytes, followed by the 64-byte randomizer, 8,384 WOTS+ bytes and
the siblings in leaf-to-root order.

## What the proofs cover

- `Block.reservation` relates the selected leaf to the current epoch,
  reserved plan, slot and block. `Block.publicKey_valid` proves the key
  fits the profile's [132-byte codec](lean/Cylor/Keys.lean).
- With deterministic hashes, `sign_shape` proves a matching reservation
  yields the exact signature length and decodes at the reserved leaf.
  `verify_index` requires successful decoding of both records and the
  expected leaf on acceptance. These results apply to all v3 profiles.
- `climb_path` proves path recovery in the generated tree. `recover_honest`
  combines it with the actual WOTS+ signing and reconstruction functions
  for every digest.
- [`Xmss.verify_honest`](lean/Cylor/Xmss.lean) carries reconstruction through
  serialization. With deterministic hashes and a matching reservation on
  a generated block, `signReserved` produces bytes that `Xmss.verify`
  accepts under the encoded block key at the reserved leaf on the same
  input. [`Wots.fromBytes_toBytes` and `digests_roundtrip`](lean/Cylor/DigestBytes.lean)
  recover all 131 WOTS+ elements and each 64-byte sibling in wire order.
  Reversing the siblings restores the generated path at heights 10, 16 and 20.

The calling service must bind the block and input to the correct root
and reserved request, fence other workers through entry and prevent
snapshot replay. The allocator state passed to the primitive can be
copied. Only the [state authority](BACKEND.md) can enforce one invocation
and permanent skips across failures. Retransmit cached certificates verbatim.
Applying the proofs to the native executable assumes each successful
provider call agrees with the modeled digest.
[Compiler, runtime, ABI, OpenSSL and provider assumptions](README.md#what-the-executable-trusts)
still apply. The checks establish neither side-channel resistance nor
cryptographic security.

## Reproduce the comparisons

From the repository root with the [native dependencies](README.md#native-digests-and-v3-derivations),
run `make -C security check` for the offline suite. The [fixture driver](lean/crypto/CheckCrypto.lean)
uses public test material only. The [Python comparison](model/test_xmss.py)
checks exact encoding, index limits, altered key and signature fields,
wrong messages, length changes and provider failures.

For the exact reference run, use the original 64-byte
[harness](baselines/reference_check-v3.c) from revision `e4e4043`.
The Makefile fetches and
compiles [xmss-reference at 171ccbd26f098542a67eb5d2b128281c80bd71a6](https://github.com/XMSS/xmss-reference/tree/171ccbd26f098542a67eb5d2b128281c80bd71a6)
with GCC and libcrypto.

```sh
make -C security xmss-reference REF_HARNESS=baselines/reference_check-v3.c
```

| Height | Identifier | Signature bytes | Trees generated by Lean in this comparison |
|---|---|---|---|
| 10 | 4 | 9,092 | Four full trees, each with 1,024 leaves |
| 16 | 5 | 9,476 | No full tree. Three individual verification paths |
| 20 | 6 | 9,732 | No full tree. Three individual verification paths |

- `.build/triples` contains the 33 Python triples from `check.py --dump`.
  Lean and C accepted all 33 and rejected each mutation. For the first
  three inputs, Lean rebuilt block zero at paths `()`, `(0)` and `(0,0)`
  from the [§9 seed](../docs/cylor-xmss-spec.md#9-reproducibility-checks).
  All three keys and signatures matched byte for byte. Python supplied
  the framed inputs, including the child descriptors.
- `.build/xmss-triples` starts with Lean's key and signatures for leaves
  0 and 1,023 at slot `(17)`, block 1 of profile `0x12`. The master seed is
  SHA-512 of ASCII `Cylor v3 XMSS public fixture`. Python independently
  generated the full tree and identical records. Six further triples use
  Python WOTS+ keys and synthetic sibling digests at the first, alternating-bit
  and last indices of the two larger heights. Lean and C verified all eight
  and rejected their mutations.
- For triple zero in **each** directory the C harness also reproduced
  the public key and first signature from the three seeds, byte for byte.
  The C signer was exercised only at leaf zero of height 10.
