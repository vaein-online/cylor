# A 256-bit profile for chain transactions: what it saves and what is still open

Evaluation for compact blockchain signatures · Candidate, not adopted · [Version 3](cylor-xmss-spec.md) is unchanged · 12 December 2026

**A transaction that carries 9,160 signature bytes under version 3 carries 2,536 under the candidate: 3.6 times fewer.** **Do not adopt it on this evidence.** The main gaps: an October 2026 preprint on the SHA-256 message hash of exactly these XMSS parameter sets, which we could not obtain; an unproved estimate below 2^128 for a single key that falls with every key on the chain; and a working state authority, because signing twice at one position is practical to exploit at 32 bytes. Byte counts establish no security level.

Run it:

```sh
make -C security profile256      # 43 checks, the byte table, the estimates. About 10 seconds.
```

```python
from cylor256 import Signer, verify                # in security/model

if __name__ == "__main__":                         # key generation starts worker processes
    s = Signer(bytes(range(64)), 0x22)             # three levels of 2,048 positions
    sig = s.sign(b"example", b"\x00\x00\x00\x00")  # address (0,0,0): 7,945 bytes
    assert verify(s.PK, b"example", b"\x00\x00\x00\x00", sig) == (0, 0, 0)
```

## What it saves

Profile `0x22`, three levels of 2,048 positions, in bytes. A sender leaves out the parent certificates the chain already holds for the same root and path. The cases are those of [the compact transport study](../security/COMPACT.md).

| What travels with a transaction | Version 3 | Candidate | Ratio |
|---|---|---|---|
| First use of a root, or a new middle slot: the detached signature | 28,137 | 7,945 | 3.54 |
| New bottom slot, once per 2,048 messages: one certificate and the message record | 18,648 | 5,240 | 3.56 |
| Steady state: the message record alone | 9,160 | 2,536 | 3.61 |
| Average per message over a whole root | 9,164.6 | 2,537.3 | 3.61 |

The steady-state figure confirms the estimate: a 4-byte position, a 32-byte disclosure and a 2,500-byte `XMSS-SHA2_10_256` signature ([RFC 8391 §5.3.1, Table 3](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.3.1)).

These are counted apart, because they are not signature payload:

| Outside the payload | Version 3 | Candidate |
|---|---|---|
| Transport framing needed to tell the three cases apart | 0 | 0 |
| Root identifier `R`, if a transaction names its root | 64 | 32 |
| Root public key | 397 | 205 |
| Chain state per root, enough to verify the next record | 1,061 | 549 |
| Chain state per root, enough to rebuild the detached signature | 19,373 | 5,613 |

Framing is zero because the three payload lengths differ: under a trusted profile the length says how many certificates were left out. A chain's own envelope (length prefix, sender, fees) is the same for both versions. "Enough to verify" is the root key plus, for each parent certificate, its position and the descriptor it authenticated. "Enough to rebuild" keeps both certificates as sent, which an offline reader needs. The transport decides which one a chain keeps. The smaller figure is arithmetic only: the checks here always rebuild the detached signature.

## The candidate

Version 4. Everything not listed is version 3 unchanged: the profile byte, the tree and its packing into XMSS keys, the framing `F`, the labels, the record order, the five verification steps and the state rules of [§6](cylor-xmss-spec.md#6-state-rollover-and-failures).

| | Version 3 | Candidate |
|---|---|---|
| Key version, `cfg` | `U32(3) ‖ U8(profile)` | `U32(4) ‖ U8(profile)` |
| Protocol marker and HKDF salt | `cylor-slot-v3` | `cylor-slot-v4` |
| Every digest, disclosure and the instance value | 64 bytes | 32 bytes |
| XMSS keys | `XMSS-SHA2_{10,16,20}_512`, identifiers 4, 5, 6 | `XMSS-SHA2_{10,16,20}_256`, identifiers 1, 2, 3 ([RFC 8391 §5.3](https://www.rfc-editor.org/rfc/rfc8391.html#section-5.3) and [§8](https://www.rfc-editor.org/rfc/rfc8391.html#section-8), [SP 800-208 §5.1, Table 10](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25)) |
| WOTS+ | `WOTSP-SHA2_512`, 131 chains | `WOTSP-SHA2_256`, 67 chains |
| Secret chain starts | `SHA-512(toByte(4,64) ‖ SK_SEED ‖ PUB_SEED ‖ ADRS)` | `SHA-256(toByte(4,32) ‖ SK_SEED ‖ PUB_SEED ‖ ADRS)`, the `PRFkeygen` of [SP 800-208 §5.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=26) |
| Disclosure link and root identifier | SHA3-512 | SHA3-256 |
| Seed derivation | HKDF-HMAC-SHA-512, 64-byte master seed, 64-byte outputs | The same function and seed size, 32-byte outputs |
| XMSS public key, slot descriptor `D` | 132, `64 + 132g` | 68, `32 + 68g` |
| Root public key | `5 + 64 + D` | `5 + 32 + D` |
| XMSS signature `L` | `4 + 64 + 131·64 + 64h` | `4 + 32 + 67·32 + 32h` |
| Detached signature | `1 + d(68 + L) + (d−1)D` | `1 + d(36 + L) + (d−1)D` |

Four rules keep the versions apart.

1. **Fresh root.** A candidate root comes from its own new 64-byte master seed. No version 3 key, signature or history converts into a candidate one.
2. **Dispatch by the trusted key.** The first four bytes of the trusted key select the verifier. A detached signature carries no version: its first byte is the profile byte in both versions, and version 3 defines all 256 values.
3. **No fallback.** The selected verifier's answer is final. A rejected signature is never offered to another verifier. The dispatcher modelled here knows versions 3 and 4 and refuses every other key version.
4. **Nothing is shared.** The salt, the marker in every signed frame and `cfg` in every derivation differ, so even one seed used for both versions against rule 1 gives unrelated keys. SHA-256 and SHA3-256 are different functions from SHA-512 and SHA3-512, not their first halves. Cutting a version 3 signature down to the candidate's exact layout therefore yields bytes that fail the first XMSS check.

Version 1 also used 256-bit digests. The candidate does not revive it. It takes the next free version number, and archived version 1 and 2 signatures stay with their original verifiers ([§3](cylor-xmss-spec.md#3-canonical-encodings-and-primitives)).

The seed derivation stays at 512 bits on purpose. It costs no bytes on the wire. Every root uses the same salt, so the search for the seed of any one of many roots keeps the margin of version 3.

| Test vector | Value |
|---|---|
| Inputs | Profile `0x22`, seed bytes `00 01 … 3f`, context ASCII `example`, message `U32(0)`, address `(0,0,0)` |
| Root identifier `R` | `f03749fd2f543eb6c1b5007599ae372e317299dfaf364a047f0dd7e77fcd491a` |
| Detached signature | 7,945 bytes, SHA-256 `a09d67184be42fcff8987a7f61c3b27437677b808c6072eb1476f401224f124c` |

## What was checked, and what kind of check it was

Each line printed by `make -C security profile256` names its kind.

| Kind | Shows | Does not show |
|---|---|---|
| LAYOUT, 19 checks | The byte counts equal each model's own size table for all 256 profiles of both versions, and the lengths of real keys and signatures at profiles `0x00`, `0x13` and `0x22`. 512 synthetic signatures are cut and rejoined in 4,352 ways. One byte short, one byte long, a missing certificate, a wrong profile byte, malformed keys, the other version's keys and lengths, and an out-of-range position are refused. | Anything about security. No hash decides any of these outcomes. |
| CRYPTO, 19 checks | Real signatures verify at ten addresses, across the block boundary, both rollovers and the last position, and in two other shapes. A chain rebuilds and verifies what is sent in all four cases, in both versions. One flipped bit in each of the 7,945 signature bytes is rejected. So are spliced records, a certificate offered as a message record and a cut-down version 3 signature. After a rejection the other verifier is never called. | A security level. One model checks itself. Only height 10 is instantiated: identifiers 2 and 3 are checked for length alone. |
| STATE, 5 checks | One signing call per physical leaf. Cutting, sending and resending make no signing call. After the chain is restored to an earlier state the signer moves on to a fresh position. A position reserved and then lost is never handed out again. | Durable storage, rollback protection, several owners. The counter lives in memory. |
| `make -C security reference256` | The code of the RFC 8391 authors verifies the 30 key, input and signature triples of the fixtures, 17 of them distinct `XMSS-SHA2_10_256` signatures. It rejects each altered one and regenerates the first key and signature byte for byte. | Anything above XMSS: framing, derivation and disclosures exist only in this model. |

The reference target downloads and compiles third-party C code. The same run now passes for version 3 as well, with 33 triples and 18 distinct signatures.

## What shorter digests change

Work figures are log2, classical / quantum, for generic search, printed by [`bounds256.py`](../security/model/bounds256.py) with the formulas of version 3. They are conditional estimates, as [the bounds discussion](../security/BOUNDS.md) explains. Quantum figures that pool many targets need quantum memory as large as the pool and are theoretical.

| Generic search | Version 3 | Candidate |
|---|---|---|
| One target: a chain value, tree node, message digest or disclosure | 512 / 256 | 256 / 128 |
| A collision in the root identifier, found by the key owner | 256 / 171 | 128 / 85 |
| Message digests with 2^40 signatures public on the chain | 472 / 236 | 216 / 108 |
| Message digests with 2^64 signatures public on the chain | 448 / 224 | 192 / 96 |
| Two random messages signed at one position, then a forgery (median) | 128 / 64 | 59 / 29 |
| The same when the attacker picks the second message among 4,096 | 71 / 36 | 28 / 14 |

### Signature authentication

**What the standards say.** RFC 8391 gives n = 32 "a classical security level of 256 bits" and post-quantum security of 128 bits, estimated from "the best-known generic attacks" ([§5](https://www.rfc-editor.org/rfc/rfc8391.html#section-5), [§9.1](https://www.rfc-editor.org/rfc/rfc8391.html#section-9.1)). NIST lists SP 800-208 XMSS with SHA-256 at 256 bits of classical strength and category 5, the level of a key search on AES-256 ([IR 8547, October 2026, Table 3](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf#page=23), categories in [Table 1](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf#page=22)). The same report says stateful schemes "are not intended for general use" ([§2.1.1](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf#page=10)).

**Why that label does not carry over.** It is given to XMSS as SP 800-208 specifies it. The candidate uses those parameter sets inside a different protocol. It derives every key seed from one master seed, where SP 800-208 requires a separate random seed for each XMSS key and modules that never export keys ([§6.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=30), [§8.1](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=37)). In its favour, these are the approved sets, while version 3's SHA-512 sets are outside SP 800-208 ([§5, note 5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25)).

**The message hash is the open point.** RFC 8391 hashes the root and index with each message. On the assumption "that the used hash function is a random function", a forger facing many users then still needs 2^n calls ([§9.1](https://www.rfc-editor.org/rfc/rfc8391.html#section-9.1)). SHA-256 processes a message block by block through a 256-bit state, so that assumption fails for long inputs. A preprint of October 2026 addresses exactly this hash: [Strenzke, *A Kelsey–Kohno Attack Variant against SHA-2 Message Digests in HSS/LMS and XMSS*](https://eprint.iacr.org/2026/2635).

> **We could not obtain the preprint.** The archive refused automated access. The next paragraph is its abstract as relayed by search results and one news summary, not our reading of the paper. It has no peer review yet. Read it before relying on any number here.

As relayed, it describes an attack of the [herding](https://eprint.iacr.org/2005/281) kind that pools signatures from any number of keys. With 2^64 signatures it is said to need about 2^166 compression calls for messages of up to 4 GiB, against a nominal 2^256, and to leave the SHAKE256 parameter sets unaffected.

- On a chain every root's signatures are public together, so the pool is the whole chain, not one key.
- The many-signature rows above count one target per signature. Long messages add targets, which is how the preprint goes below them.
- Our reading, not from a source: the verifier rebuilds the signed frame, so a forger chooses only the XMSS randomizer and the message bytes. Merging many states needs many message blocks. Short messages with a hard cap on context plus message would leave little room. This needs analysis against the paper.
- FIPS 205 is the precedent. For categories 3 and 5 it replaced SHA-256 by SHA-512 in `H_msg`, `PRF_msg`, `H` and `T_l` "based on weaknesses that were discovered when using SHA-256 to obtain category 5 security". It also added inputs to `H_msg` "to mitigate multi-target long-message second preimage attacks" ([Appendix A](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=61), definitions in [§11.2.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=56)). One of its three cited sources is [Perlner, Kelsey and Cooper](https://eprint.iacr.org/2022/1061), whose abstract reports about 40 bits lost in SPHINCS+ through the hash over a WOTS+ public key. RFC 8391 compresses that key with a tree of short keyed calls. We found no published statement on whether the result carries over.
- `XMSS-SHAKE256_{10,16,20}_256`, identifiers `0x10` to `0x12`, have the same n, w, len and h and so the same signature sizes ([SP 800-208 §5.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=27)). They are an alternative at identical sizes. Not modelled here.

**Reuse of a position.** Reuse is loss of the key in both versions ([README, point 1](../security/README.md#conditions-and-open-ends)). What changes is how fast. With two random messages signed at one position, a forgery costs about 2^59 hash trials at 32 bytes against 2^128 at 64 bytes. When the attacker picks the second message among 4,096, it costs about 2^28 against 2^71. Both 32-byte figures are practical today, so the candidate depends on the reservation rule with no margin.

### Root and disclosure binding

**Root identifier.** With the full key pinned, authenticity uses no property of `R`: the [Lean theorem](../security/lean/Cylor/Unforgeable.lean) holds for any `R`. What weakens is every use of `R` as a name.

- A collision is the key owner's attack: two keys, one identifier, either shown later. It costs 2^128 classical and about 2^85 quantum in theory ([Zhandry, Theorem 3.1](https://arxiv.org/pdf/1312.1027#page=4)). NIST's category 2 is defined as this search on a 256-bit hash ([IR 8547, Table 1](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf#page=22)). SP 800-208 makes the same point for its shorter digests ([§9.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=40)).
- A second preimage is the outsider's attack: a key of its own under an existing identifier. It costs 2^256 for one root and 2^(256−t) with 2^t roots on the chain, because all roots hash under the same framing. It matters only where a chain stores the 32-byte identifier in place of the 205-byte key.

**Disclosure chain.** Authenticity does not rest on it: the theorem holds with the chain check removed. Its one job, keeping unreleased disclosures unpredictable, now rests on a 256-bit preimage, 256 / 128. Slots do not pool, because each link hashes its own instance value and path. A verifier must still check the XMSS signature of every record. Accepting a record because its disclosure links to an earlier one would move authentication onto the chain's 32-byte values.

**History.** [History revision 2](cylor-xmss-history.md) is defined for version 3 keys and 64-byte values. A history for the candidate would bind through collisions of a 256-bit hash, the category 2 line above. None is designed here.

### Many keys

The [v3 estimator](../security/BOUNDS.md#reconcile-the-old-estimator) assumes one term per XMSS key and uses placeholders for seed derivation and the PRFs. The table shows where this historical sum reaches one, in log₂ quantum queries. Neither column gives a proved bound.

| Keys in the estimate | Version 3 | Candidate |
|---|---|---|
| One XMSS key | 248.2 | 120.2 |
| One root, profile `0x22`, 2^20 messages | 238.5 | 110.5 |
| One root, profile `0x22`, all 2^33 messages | 225.5 | 97.5 |
| 2^30 roots of 2^20 messages each | 208.5 | 80.5 |

The candidate’s estimate is below 128 even for a single key, and it falls with every key added.

- **Pooled across keys and roots:** message digests and root identifiers, as above. Also the randomizer keys: `PRF(SK_PRF, index)` takes no public seed or address, so a guessed 32-byte `SK_PRF` can be tested against every key at once. That is no lower than the many-signature rows.
- **Not pooled:** chain values and tree nodes. Each call is keyed by its key's public seed and address. Secret chain starts include them too, the expansion SP 800-208 prescribes ([§6.2](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=30)).
- **Master seeds:** one salt for all roots, so seeds pool. At 512 bits the search for one of 2^40 seeds stays at 472 / 236. A 32-byte seed would give 216 / 108.

## What transfers from the version 3 argument

| Premise | For the candidate |
|---|---|
| A forged signature contains an XMSS forgery ([`unforgeable`, `extract`, `address_authentic`](../security/lean/Cylor/Unforgeable.lean)) | Transfers. [`Scheme`](../security/lean/Cylor/Scheme.lean) takes XMSS, key lookup and the chain check as parameters and names no digest size. Its framing lemmas ([`F_third`, `label_ne`](../security/lean/Cylor/Unforgeable.lean), [`fields_inj`](../security/lean/Cylor/Encoding.lean)) cancel the marker, so they hold for `cylor-slot-v4`. Re-check them in Lean with the new constant. |
| One signing call per position, through interruptions ([allocator proofs](../security/ALLOCATOR.md)) | Transfers unchanged. The profile byte and the packing are the same. |
| Distinct derivation inputs (`kdfInfo_inj`) | Transfers. The pseudorandomness of HKDF-HMAC-SHA-512 is the same assumption, now with 32-byte outputs. |
| The verifier needs no property of the root identifier | Transfers. |
| Sizes, offsets and descriptor layout (`Packing`, `Profile`, `SigningInputs`) | New constants 32, 68 and 67, and key version 4 in place of 3. Mechanical, not done. The Python checks here are tests, not proofs. |
| An XMSS forgery breaks a hash property ([Barbosa et al.](https://eprint.iacr.org/2023/408), [Grilo et al.](https://arxiv.org/abs/2010.15103)) | The abstract results allow different digest sizes. The proposed instantiation and the sum across keys still need justification. |
| The message hash behaves like a random function ([RFC 8391 §9.1](https://www.rfc-editor.org/rfc/rfc8391.html#section-9.1)) | Does not support 2^256 at this size. New analysis needed, starting from the preprint. |
| SHA-256 as RFC 8391 keys and masks it meets the ideal bounds ([Drake et al.](https://cic.iacr.org/p/2/1/13)) | Open for version 3 too. At 32 bytes there is no slack to absorb it. |
| History binding | Does not exist for the candidate. |

## Open risks and recommendation

The saving is established: 3.5 to 3.6 times fewer bytes in every case. The security level is not. Before any adoption decision:

1. **Obtain and read ePrint 2026/2635, then settle the message hash.** Either a hard cap on context plus message with an analysis of the signed frame, or the SHAKE256 sets of SP 800-208 §5.3 at identical sizes. Then redo the many-signature rows.
2. **Settle what the proofs can support.** Removing the key multiplier alone leaves the single-key estimate around 2^120. Establish a justified per-key result and a reduction for all keys before choosing a target.
3. **Decide what a chain pins.** The 205-byte key keeps the version 3 argument. A 32-byte identifier adds the collision and many-root rows.
4. **Finish the state authority first.** Reuse of a position is practical to exploit at 32 bytes. The signing authority must keep its own irreversible reservations across reorganisations and restores. No transaction nonce is needed or used.
5. **Re-check the Lean framing and sizes** with the candidate's constants, and write a second implementation of the layer above XMSS.

Not examined: side channels, the cost of verification on a chain, the 192-bit parameter sets of SP 800-208, and a history revision for the candidate.

## Files

| File | What it is |
|---|---|
| [`security/model/cylor256.py`](../security/model/cylor256.py) | The candidate, runnable. It shares no code with the version 3 model. |
| [`security/model/compact.py`](../security/model/compact.py) | The byte counts, what is sent, and the dispatch by trusted key. |
| [`security/model/test_profile256.py`](../security/model/test_profile256.py) | The 43 checks. |
| [`security/model/bounds256.py`](../security/model/bounds256.py) | The estimates at both digest sizes. |
