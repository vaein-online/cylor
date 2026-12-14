# Recursive slot signatures with hash-chain disclosure

**Functional specification, version 3 · 512-bit hash profile · 11 December 2026.** A signer publishes one root public key. Each signature discloses one hash-chain value per slot on the path from the root. The final record gives the message position within the bottom slot. A verifier with the root, application context, message bytes, and signature can verify any position offline, including the last one it ever receives. Neither party needs to keep the history of messages.

The construction uses an XMSS signature to authenticate each disclosure and what it authorizes. An upper position authorizes exactly one child slot. A bottom position authorizes exactly one message. With three levels of 2,048 positions each, one root provides **8,589,934,592 message positions**. A concrete encoding below gives a **397-byte public key** and a **28,137-byte detached signature** for that example.

## 1. What the research establishes

| Prior work | What carries into this design |
|---|---|
| Reverse hash chains | Publishing an endpoint lets someone authenticate a later preimage by hashing it toward that endpoint. The first disclosure is one step from the endpoint. After seeing a disclosure, anyone can copy it or compute all earlier disclosures in that chain. An expression such as a hash of the disclosed value and a document can therefore be recomputed for any document. [One-Time Password System, RFC 2289 §3](https://www.rfc-editor.org/rfc/rfc2289.html#section-3) |
| Timed key disclosure | TESLA handles disclosure by authenticating packets under a still-secret key and checking their arrival time before accepting the key. That timing assumption changes what an offline reader can verify. This design instead gives the reader a public signature on the actual bytes. [TESLA, RFC 4082 §3](https://www.rfc-editor.org/rfc/rfc4082.html#section-3) |
| One-time signatures made from chains | WOTS+ represents the message digest and checksum as positions on private hash chains. XMSS authenticates each WOTS+ public key with a Merkle tree. The verifier reconstructs the WOTS+ public key from a signature and checks its path to the block root. [RFC 8391 §§3–4](https://www.rfc-editor.org/rfc/rfc8391.html#section-3.1) |
| Recursive certification | In HSS, a parent LMS leaf signs a child public key and a bottom LMS leaf signs the message. XMSS multi-tree also authenticates lower tree roots at higher layers. These are the closest precedents for the multiplicative capacity and on-demand creation of lower trees. [HSS, RFC 8554 §6](https://www.rfc-editor.org/rfc/rfc8554.html#section-6) · [XMSS multi-tree, RFC 8391 §4.2](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.2) |
| State and storage | A deterministic seed regenerates used keys as easily as unused keys. Durable allocation prevents reuse across failures. Reverse-chain traversal also gives a genuine time–space trade-off, so a signer can keep a few checkpoints and regenerate intervening values. [RFC 10033 §§5–6](https://www.rfc-editor.org/rfc/rfc10033.html#section-5) · [Jakobsson, *Fractal Hash Sequence Representation and Traversal*](https://markus-jakobsson.com/papers/jakobsson-isit02.pdf) |

The specific addition to hierarchical signing is a publicly checkable sequence of disclosures at **every** level. Two disclosures from the same slot can be linked by hashing the later one forward by their index difference. Authorization still comes from the signatures. If the only requirement is many signatures under one small public key, HSS already supplies that property. The extra disclosures earn their space when an application needs that public chain relation. NIST's recommendation covers named LMS/HSS and XMSS schemes. The envelope, slot descriptors, and signed records below define a separate research protocol. [NIST SP 800-208](https://csrc.nist.gov/pubs/sp/800/208/final)

## 2. Tree, keys, and trust

A **slot** is one node in the key tree, with its own disclosure chain. A **position** is a numbered entry in that slot. The configuration specifies the depth `d` and one common number of positions `b` per slot across all layers. A slot's address `P` lists the positions taken from the root to reach it. The root slot has the empty address. Position `i` in an internal slot opens the child slot at `P || i`, where tuple concatenation appends one integer. Position `i` in a bottom slot signs one message. With two layers, the root can open `b` child slots with `b` message positions each. At depth one, the root signs the messages directly.

For example, `(4,17,9)` means position `9` in the bottom slot at address `(4,17)`. Two successive documents at `(4,17,8)` and `(4,17,9)` carry identical root and middle records. Hashing the second document's bottom disclosure once gives the first document's bottom disclosure. Each document has its own one-time signature. At `(4,18,0)` the root record still applies, one hash links middle disclosure 18 to middle disclosure 17, and the new bottom chain begins at its own certified endpoint.

| Object | Visibility and purpose |
|---|---|
| Master seed | A uniformly random 64-byte secret. It determines every slot, chain tail, and XMSS key pair. Recreating a signer under this seed requires the authoritative signing state. |
| Slot descriptor | Public. Commits to the endpoint of the slot's disclosure chain and the ordered XMSS public keys authorized to act in the slot. |
| Position disclosure | The next preimage in the slot's chain. The signer reveals it alongside the signature for that position. Disclosure never releases an XMSS secret or a seed used to generate another slot. |
| Child certificate | A parent signature on a child's complete descriptor, its address, and the parent disclosure. The same certificate bytes accompany every message below that child. |
| Root public key | The trusted starting point. The application pins these bytes or authenticates them through its existing identity mechanism. A signer-supplied replacement root has no authority. |

Descendants are deterministic for the seed holder. A public verifier learns that a particular child belongs to the tree when it checks the parent certificate. The root key grants the parent this authority. It does not publish a precomputed commitment to the exact contents of every future child. This distinction makes it possible to create a new bottom slot without traversing billions of descendants during setup.

## 3. Canonical encodings and primitives

Version 3 uses full **512-bit (64-byte) digests** throughout. SHA3-512 hashes disclosures and the root identity. HKDF-HMAC-SHA-512 derives seeds. SHA-512 is the hash inside XMSS, including its message digest, WOTS+ chains, and Merkle nodes. Version 1 used 256-bit digests. The registered LMS profiles have 24- or 32-byte outputs, so version 3 uses the published 64-byte XMSS parameter sets. Version 3 requires a fresh root. For archived v1 and v2 signatures, select the original verifier using the trusted key version. Never fall back to a legacy verifier after v3 rejection. [RFC 8391 §§5.1–5.3](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.1) · [IANA LMS parameter registry](https://www.iana.org/assignments/leighton-micali-signatures/) · [HKDF, RFC 5869](https://www.rfc-editor.org/rfc/rfc5869.html) · [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final)

- `U8(x)` encodes one unsigned byte. `U32(x)` and `U64(x)` encode unsigned integers in big-endian order at exactly four and eight bytes, respectively. `||` between byte strings means concatenation. `B(x) = U64(byte_length(x)) || x`. Labels below are literal ASCII, with no terminator.
- `F(label, x1, …, xn) = B("cylor-slot-v3") || B(label) || U32(n) || B(x1) || … || B(xn)`. Every field supplied to `F` is already a byte string. Version 3 uses the literal `cylor-slot-v3` as its protocol marker and HKDF salt. Implementations use those exact bytes to reproduce existing keys and signature vectors.
- `path(P)` concatenates the `U32` digits of `P`. For the root it is the empty byte string. `cfg = U32(3) || U8(profile)`. The version fixes WOTS+ type 2 (RFC 8391 `WOTSP-SHA2_512`, Winternitz base 16).
- The first byte of every detached signature is the same `U8(profile)` that appears at offset 4 of the public key. Bits 7–4 encode `d − 1`. Bits 3–0 encode `log₂(b) − 9`. Decode with `d = 1 + (profile >> 4)` and `b = 1 << (9 + (profile & 15))`. The field occurs once per signature. Key generation accepts only integer depths 1 through 16 and a uniform power-of-two width from 512 through 16,777,216. Reject any other configuration before encoding.
- Low-nibble codes `0…F` select, in order, 512, 1,024, 2,048, 4,096, 8,192, 16,384, 32,768, 65,536, 131,072, 262,144, 524,288, 1,048,576, 2,097,152, 4,194,304, 8,388,608 and 16,777,216 positions. Thus `0x00` means one layer of 512, `0x22` means three layers of 2,048 and `0xFF` means sixteen layers of 16,777,216. All 256 byte values are defined. Each actual path digit remains a separate zero-based `U32(i)` in its record.
- Each block carries the separate XMSS identifier 4, 5, or 6 for height 10, 16, or 20 respectively. Reject any version, type, or height mismatch. [RFC 8391 parameter identifiers](https://www.rfc-editor.org/rfc/rfc8391.html#section-8)
- All remaining lengths follow from the trusted configuration. Reject unsupported values, missing or extra fields, arithmetic overflow, lengths that cannot be encoded, and trailing bytes. Treat context and message as opaque byte strings with lengths supplied by the caller. An application signs its exact serialized document and uses a context identifying its protocol and purpose.

### Packing positions into standard XMSS keys

For a slot of size `b`, choose the largest RFC 8391 tree height in `{10,16,20}` with `2^h ≤ b`. Use height 10 when `b < 1,024`. Let `s = 2^h` and `g = ceil(b/s)`. The slot descriptor contains `g` ordinary XMSS public keys in block-number order. Logical position `i` uses block `floor(i/s)` and physical XMSS leaf `q = i mod s`. Both signer and verifier enforce `i < b`, including for a partially used last block.

For 2,048 positions this gives two standard height-10 XMSS trees of 1,024 leaves each. Logical positions 1,023 and 1,024 select different XMSS public keys and leaf numbers 1,023 and 0. This realizes exactly 2,048 usable positions with the published XMSS type codes. [RFC 8391 §5.3](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.3)

## 4. Key generation and disclosures

Given master seed `S`, compute the following. The final argument of `K` is the output length in bytes. Text labels passed to HKDF or `F` use the encoding in §3.

```text
prk = HKDF-Extract(salt = "cylor-slot-v3", IKM = S)
K(label, P, extra, n) = HKDF-Expand(prk, F(label, cfg, path(P), extra), n)
N = K("instance", (), empty, 64)

Link(P, x) = SHA3-512(F("link", cfg, N, path(P), x))
z[b] = K("tail", P, empty, 64)
for j from b−1 down to 0:
    z[j] = Link(P, z[j+1])
```

The slot endpoint is `z[0]`. Position `i` discloses `r = z[i+1]`. Position zero is checked by hashing once. Position `b−1` reveals the chain tail and is checked by hashing `b` times. Here the public “original key” is the endpoint. Each newly disclosed value is a **preimage** of the preceding one. The tail has no purpose outside this chain.

For each block number `t`, derive three 64-byte seeds by evaluating `K(label,P,U32(t),64)`. The labels `"xmss-sk"`, `"xmss-prf"`, and `"xmss-pub"` give the private WOTS+ derivation seed `SK_SEED`, the private message-randomizer seed `SK_PRF`, and the public `PUB_SEED`, respectively. Use a separate single-tree XMSS instance for each block. To make roots reproducible, use the authors’ reference key expansion. For WOTS+ leaf `q` and chain `j`, its private chain start is `SHA-512(toByte(4,64) || SK_SEED || PUB_SEED || ADRS)`. Here `toByte(x,n)` is the unsigned big-endian encoding in `n` bytes, and `ADRS` is eight concatenated U32 words `(0,0,0,0,q,j,0,0)`. The 32-byte address encodes coordinates. All digest outputs are 64 bytes. Build the WOTS+ public keys, L-trees, and XMSS Merkle root per RFC 8391. Encode each 132-byte public key as `U32(XMSS identifier) || Merkle root || PUB_SEED`. Labels and addresses separate the derivation inputs. The security argument assumes the resulting seeds look independent. Instantiate children on demand. [XMSS key generation](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.7) · [Reference key expansion](https://github.com/XMSS/xmss-reference/blob/171ccbd26f098542a67eb5d2b128281c80bd71a6/wots.c)

```text
D(P) = z[0] || XMSS_public_key[0] || … || XMSS_public_key[g−1]
PK   = cfg || N || D(())
R    = SHA3-512(F("root", PK))
```

`KeyGen` returns `PK` and initializes the root counter to zero. A new independent root uses a fresh 64-byte master seed. Use the RFC 8391 deterministic, pseudorandom 64-byte message randomizer `PRF(SK_PRF, toByte(q,32))` for the reserved block leaf. Cache each completed child certificate verbatim. Repeated signing still consumes a new leaf. [XMSS signing, RFC 8391 §4.1.9](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.9)

## 5. Signing and offline verification

### Sign

Allocate positions in increasing order, descending through one active branch. For a new child at parent `P` and position `i`, obtain `Dchild = D(P || i)` and `r = z[i+1]` from the **parent** chain. Use the reserved parent XMSS leaf to sign the exact bytes below. Store the child certificate for as long as its subtree is active.

```text
child_input  = F("child", R, path(P), U32(i), r, Dchild)
child_record = U32(i) || r || Dchild || XMSS_signature(child_input)
```

At the bottom slot `P`, obtain its own disclosure and sign the caller's context and message `M` with the reserved bottom leaf.

```text
message_input  = F("message", R, path(P), U32(i), r, context, M)
message_record = U32(i) || r || XMSS_signature(message_input)

detached_signature = U8(profile) || child_record[0] || … || child_record[d−2] || message_record
```

There are exactly `d−1` child records in root-to-leaf order. At depth one, the profile byte is followed directly by the message record. The XMSS signatures follow RFC 8391 §4.1.8. Both the record type and every field that affects authority are covered by the appropriate signature. The block and physical leaf follow from the signed position. The function `XMSS_signature` here means the stateful operation on that exact reserved leaf, with reservation semantics as in §6.

### Verify

Take `(trusted PK, expected context, M, detached_signature)`. Return `invalid` on any failed step. On success return `valid` and the authenticated tuple of digits. The caller may discard the tuple.

1. Parse `cfg, N, D(())` from the trusted key. Require version 3. Decode the trusted profile. Require a leading signature byte equal to that profile and the exact total signature length from §7 before processing records or allocating buffers from their contents. Consume that byte. Validate the root descriptor. A descriptor has exactly `64 + 132g` bytes. Check every embedded XMSS public key's length and expected height-specific XMSS algorithm identifier. Compute `R` from the original canonical key bytes. The root identifier commits to the profile in `PK`, and every XMSS record signs that identifier. Initialize `P = ()` and `D = D(())`.
2. At each level read the four-byte digit `i` and the 64-byte disclosure `r`. Reject `i ≥ b` before doing chain work. At internal levels read exactly one descriptor sized and validated for the next level. Read exactly one XMSS signature sized for the **current** level and the fixed WOTS+ parameters.
3. Select public key `D.keys[floor(i/s)]`. Require the leaf number encoded in the XMSS signature to equal `i mod s`. Reconstruct `child_input` or `message_input` as above, using the expected context and the supplied message at the bottom. Run the RFC 8391 XMSS verifier with the selected key. Require success before spending work proportional to the claimed position index.
4. Starting with `x = r`, apply `x = Link(P,x)` exactly `i+1` times. Require the result to equal the endpoint in `D`.
5. For an internal record, adopt the verified child descriptor and append `i` to `P`. For the bottom record, require end of input and return the full path including the bottom digit. A verifier can check signatures received out of order, with gaps, or long after all involved slots have closed. [XMSS verification, RFC 8391 §4.1.10](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.10)

A position tuple also gives a zero-based ordinal. Start at zero and for each digit replace the accumulator by `accumulator × b + digit`. The wire format uses digits directly so a large capacity never wraps a fixed-size global counter.

## 6. State, rollover, and failures

Signing has one authoritative, durable state per root. It contains the root identity, the next unused digit at each active slot, the addresses of those slots, and the exact parent certificates by which they were opened. Counters live in the range `0…b` inclusive. The terminal value `b` means the slot has allocated its final position. Allocation, certificate activation, and recovery are serialized per root. A worker that has lost exclusive ownership must be fenced from issuing or committing any further signing operation.

| Transition | Required behavior |
|---|---|
| Reserve a position | Atomically select `i = next` and persist `next = i+1` under rollback protection **before invoking XMSS signing**. The physical leaf follows from that reservation. A crash after this write consumes the position. A persistence error or uncertainty about ownership stops signing until the authoritative state is recovered. |
| Activate a child | Build its public descriptor, reserve one parent position, sign it once, and durably install the exact certificate with the child's address and counter zero. Activate the child only if this entire installation commits. If a crash consumes the position before activation commits, skip its whole subtree. |
| Sign a document | With a complete active branch, reserve a bottom position and create the message record. Return it with the active certificates. If delivery or signing fails after reservation, a retry consumes a fresh position. An application with an already stored complete signature can retransmit those exact bytes. |
| Roll over | Finish the active child even if its parent counter already equals its limit. When the bottom is exhausted, close it and return to the nearest ancestor with an unused position. Close exhausted ancestors that have no live child. Certify the new child and descend as needed. Drop inactive certificates and caches after committing the updated state. |
| Exhaust the root | Once the root has no unused position **and no live child with remaining capacity**, return `exhausted` on every subsequent signing request. A successor has a new public key and needs its own authenticated distribution. |
| Restart or restore | Resume only from a verified, rollback-protected current state under exclusive ownership. Public traversal caches can be rebuilt from the seed. If a committed active certificate is lost, abandon that entire child if the parent allocation is provably current. If an authoritative allocation boundary cannot be established, retire the affected root. A seed alone cannot authorize resumption. |

These transitions permit one active branch and bounded state. Ordinary atomic file replacement handles torn writes but cannot detect restoration of an entire old snapshot. The state service must provide both rollback detection and exclusive allocation, including across clones. A hardware-backed monotonic state or an independent durable allocator with fencing can implement the contract. Lower-level XMSS code must honor the same reservations, including skips after a crash. [RFC 10033 on allocation and backup](https://www.rfc-editor.org/rfc/rfc10033.html#section-5) · [NIST SP 800-208](https://csrc.nist.gov/pubs/sp/800/208/final)

## 7. Capacity, cost, and the 2,048 example

With a common width `b` and depth `d`, nominal message capacity is `b^d`, up to `2^384` for profile `0xFF`. Ancestor certificates consume dedicated upper-level positions. Every bottom position remains available for one message unless an interrupted allocation burns it. The signer builds only the active slots. Creating the published root requires generating the root slot's local disclosure chain and XMSS public keys. The first message also requires generating the first child at each remaining level. Rolling a bottom slot repeats that local setup.

Let `L = 4 + 64 + 131 × 64 + 64h` be the XMSS signature size and `D = 64 + 132g` the slot descriptor size. Every record has a four-byte position and a 64-byte disclosure. The public key occupies `5 + 64 + D` bytes. The detached signature occupies `1 + d × (68 + L) + (d − 1) × D` bytes. The leading 1 counts the profile byte. All sizes are independent of the signed position.

| Three levels of 2,048 | Value under the example profile |
|---|---|
| First message address | `(0,0,0)` |
| First bottom slot rollover | Ordinal 2,047 is `(0,0,2047)`. Ordinal 2,048 is `(0,1,0)`. The root certificate stays the same. |
| First middle slot rollover | Ordinal 4,194,304 is `(1,0,0)`. The root certifies a fresh middle slot. |
| Last message | Ordinal 8,589,934,591 at `(2047,2047,2047)` |
| Disclosure values held if all active chains are cached | `3 × 2,048 = 6,144` values, or **384 KiB** at 64 bytes each. This count includes the three tails. The three public endpoints are in the descriptors. |
| Disclosure values held with stride-32 checkpoints | `3 × 64 = 192` values, or **12 KiB**, plus at most 31 link computations to reconstruct an arbitrary disclosure on a given chain. |
| XMSS and descriptor sizes | WOTS+ signature `131 × 64 = 8,384` bytes. Height-10 XMSS signature `4 + 64 + 8,384 + 10 × 64 = 9,092` bytes. Descriptor `64 + 2 × 132 = 328` bytes. [RFC 8391 §5.3](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.3) |
| Root public key | Configuration 5 bytes, instance value 64 bytes, root descriptor 328 bytes. **397 bytes total.** |
| Detached signature | One profile byte, three records of `4 + 64 + 9,092` bytes plus two child descriptors of 328 bytes. **28,137 bytes total**, independent of position, document size, and earlier traffic. |
| Work for a verifier starting from the root | Three XMSS verifications, plus `(i₀+1) + (i₁+1) + (i₂+1)` disclosure-link evaluations. The first signature costs three links. The last costs 6,144. |
| Work to create one slot descriptor | 2,048 disclosure links and two height-10 XMSS public keys. Each of 2,048 WOTS+ public keys uses 131 chains of 15 steps. That gives 4,024,320 WOTS+ chain steps per slot plus secret generation, L-tree compression, and Merkle hashing. Each WOTS+ chain step includes key and mask generation. |

**What fits in storage.** The full-chain figure of 6,144 hash values covers the disclosures. The signer also needs the seed, durable allocation state, active certificates, and memory for XMSS. In this example the two cached parent records occupy 18,976 bytes together. The signer can bound its cryptographic working storage well below the example's 384 KiB by using the 12 KiB checkpoint schedule and generating XMSS Merkle paths one block at a time with a stack of subtree roots. A height-10 stack and a 10-node authentication path take hundreds of bytes each. One WOTS+ public key occupies 8,384 bytes and its L-tree can be reduced in place. Faster implementations can cache complete Merkle trees. Generic process overhead, application payloads, and the physical storage cost of the rollback-protection service are outside this accounting. [Tree traversal, RFC 8391 §4.1.9](https://www.rfc-editor.org/rfc/rfc8391.html#section-4.1.9)

For stride `a`, keep `z[a], z[2a], …` through the last multiple and also `z[b]` when needed. To produce `z[i+1]`, choose the stored point with the smallest index at least `i+1` and hash it forward by the difference. With a full cache and a single active branch the chain storage scales as the **sum** of the level capacities. The total number of message positions scales as their **product**. Maintaining that small state trades memory for key-generation or path-recomputation work.

## 8. Security properties and limits

**Message authenticity.** Pin the full public key. A substituted child descriptor requires a valid parent XMSS signature on a different child record. If all child records are authentic, a different context or message requires a valid bottom XMSS signature on a different byte string. Canonical framing distinguishes these inputs, including each record’s disclosure. For a signer following §6, [Lean proves](../security/VERIFY.md#what-lean-proves) that acceptance identifies a signing invocation on the exact context and message at the returned address, or an XMSS forgery in that signature. An interrupted invocation counts even if the signer returned nothing.

For that fixed key, the argument works for any root identifier `R`. Using `R` alone to identify a key would additionally require hash binding. Practical authenticity relies on correct XMSS verification, one invocation per physical leaf and the [security of XMSS across the derived keys](../security/ACCEPTED.md#seed-replacement-across-exposed-key-blocks). Disclosure-chain preimage resistance separately protects unreleased values against prediction.

**What observing a signature reveals.** The tuple identifies the signing slot and the position within it, and therefore nominal allocation order. Hashing a later token recovers earlier tokens in the same slot. These tokens cannot authorize new messages or child keys. An observer can copy an entire valid signature. Applications that require an action to occur once can include a transaction identifier in the signed bytes and track its consumption. The position gives no trusted timestamp or evidence that every earlier position was used or delivered.

**Compromise.** A retained master seed regenerates past and future signing keys. Compromise of that seed defeats authenticity even for otherwise unused messages at old addresses. The scheme makes no forward-security claim. Disclosing a chain tail at a final position relies on the assumption that the other derived secrets remain pseudorandom under this exposure.

**Assurance.** The [reference review](../security/ASSURANCE.md) gives a research-only verdict. RFC 8391 defines the 512-bit XMSS parameters and discusses their security assumptions. NIST SP 800-208 profiles 192- and 256-bit outputs. This recursive protocol’s concrete quantum-security level remains unestablished. Hash width alone does not determine the work needed to forge a signature. [RFC 8391 §§5, 9](https://www.rfc-editor.org/rfc/rfc8391.html#section-9) · [NIST SP 800-208 §5, footnote 5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25)

## 9. Reproducibility checks

The vector uses profile `0x22` (three layers of 2,048 positions), WOTS+ type 2, the 64 seed bytes `00 01 02 … 3f`, context ASCII `example`, and message `U32(0)` at address `(0,0,0)`. It uses the same deterministic 512-bit derivations as live signing.

| Output | Expected value |
|---|---|
| Root public key identifier `R` | `cd9ceb68e2a839f9cca3ec35cf6e53bcef0ccc9d59322c782f7c799091ab74fd858a7239bff12ec1d77da488c98f73f9548dc508b8e8ce40a1c1fe140e1764a4` |
| Detached signature length | 28,137 bytes |
| SHA-512 of the detached signature | `3cfce53ac9a60b7780102cc4484fdb355c215bf99f442fac405515cb50ec011afd398f337a7b103450d48cc9269b043abbcb50761c4be450cd9ff68093215999` |

Each XMSS signature in the test was checked with the authors’ reference verifier. The one-layer 512-position profile exercised its first and last position. Both tested profiles verified signatures in reverse order and rejected all 255 substituted profile bytes, altered context and message, corrupted record fields, truncation and trailing data. The 2,048 profile exercised the block boundary, slot rollover, and final address. Regenerating the disclosures on three paths also checked the stride-32 storage calculation. [XMSS reference verifier](https://github.com/XMSS/xmss-reference/tree/171ccbd26f098542a67eb5d2b128281c80bd71a6)

A separate state-machine check enumerated all 6,724 completion traces for a toy allocator with dimensions `(2,2,3)` outside the v3 wire format when each reservation either succeeds or is consumed by a crash before child activation or message delivery. Every trace reached exhaustion, spent each addressed position at most once, and delivered surviving messages in increasing allocation order. This check models the atomic transitions of §6 and assumes a backend that implements them.
