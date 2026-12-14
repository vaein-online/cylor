# Review of Cylor’s signed document history

> **Follow-up.** This review describes the [original draft](history-proposal.txt). [History revision 2](cylor-xmss-history.md) addresses the findings with separate audit coverage, signed conflict evidence, verified checkpoint comparisons, a byte decoder, restart tests and versioned commitments. The [current tests](../security/model/test_history.py) supersede the historical reproduction below. Rollback protection outside the local store remains a deployment requirement.

**12 December 2026 · Decision — keep the construction and revise the verification rules before relying on it for audits.**

The revision fixes the original continuity problem for a reader who checks consecutive signed documents. It also gives readers a compact way to catch up across gaps. **A reader who crosses a gap verifies a commitment to addresses and document digests. The reader has no independent evidence that each missing document received a signature.** The prototype gives both paths the same result.

I reviewed the local [history proposal and executable example](history-proposal.txt) alongside [Cylor v3](cylor-xmss-spec.md) at `ef9d1b6`. The history file was untracked. Its SHA-256 was `259c297c0050141ba4ee1d722023a07e8dac707eda7444fa023f61a2e4f4591b`. The new logic exists in that file. The v3 model and Lean sources are unchanged.

## What works

The original reverse chains link positions whether or not a document was signed there. The new forward chain commits to the root, application, logical index, preceding commitment, full physical address and document digest. That distinction solves a real problem. If record 5 used address `(0,1,0)`, record 6 may legitimately use `(0,1,2)`. A reader can still check that 6 follows 5. A separate history or an abandoned reservation can account for the unused address in this history.

Separating the histories by application while retaining a single physical allocator per root is sensible. Excluding the signature bytes from the commitment also makes sense when the object being tracked is the document at an address. Requiring every signing operation to have a unique byte representation would add a dependency that the [v3 proof of non-malleability](../security/lean/Cylor/Strong.lean#L137) treats as conditional.

## Findings in priority order

### 1. High priority — preserve which records the reader actually verified

[Construction, lines 45–62](history-proposal.txt#L45) · [Verification, lines 66–82](history-proposal.txt#L66) · [Example, lines 219–229](history-proposal.txt#L219)

Consider a reader who accepted record 3 and receives record 6 with 152 bytes describing records 4 and 5. The reader verifies the signature on 6 and checks that both supplied addresses and digests lead to the predecessor commitment signed in 6. Neither intermediate signature participates in that calculation. A signer can compute those commitments from addresses and digests alone. Even the existence of corresponding document bytes is an assumption about the signer.

The example deliberately produces the same `linked` result and checkpoint as reading all the documents. A reader who started late at record 3 can reach that checkpoint as well. Equality of the commitments is useful. It does not tell an auditor how the reader arrived there.

**Recommended change.** Return the authenticated head separately from the reader’s verification history. Record whether verification started at genesis or an adopted checkpoint, which document signatures were checked, and which ranges were crossed using digests. A caller requiring a complete signed history should accept only a fully verified prefix from genesis. A caller interested in continuity alone can accept a checked bridge. Keep the distinction after restart. An adopted checkpoint should require an explicit decision and must never silently replace an existing one.

For a simple sequential reader, tracking the last fully verified prefix alongside the current head is sufficient to avoid overstating coverage. A reader who later fills gaps also needs the missing ranges and enough evidence to check them. Adding a hash of an unseen signature to a skip entry would still leave that signature unverified.

### 2. High priority — distinguish a competing record from a replay

[Outcome table, lines 70–77](history-proposal.txt#L70) · [Checker, lines 179–195](history-proposal.txt#L179) · [Two histories, lines 232–240](history-proposal.txt#L232)

I used the two versions of record 3 already in the example. Both have valid signatures and lead to different commitments. After accepting the first, the reader expects index 4.

| Next input | Observed | Recommended |
|---|---|---|
| Same record 3 again | `stale` | `stale` |
| Other signed version of record 3 | `stale` | `conflict` with both signed records retained |
| Record 4 following the other version | `conflict` | `conflict` |

The current result follows the written rule for `k < n`. That rule discards evidence even though the reader still has the last accepted package. If both histories end at record 3, a fourth record may never arrive.

**Recommended change.** After signature verification, handle `k + 1 = n` before the general stale case. Compare the recomputed next commitment with the saved one, or compare the authenticated logical records directly. A different signed predecessor, address or document at the same index is evidence of a conflict. A change in signature bytes alone does not define a new logical record. For earlier indices, use retained evidence when available. Otherwise report that the record is old and its consistency is unknown.

### 3. High priority — narrow the claim about detecting forks

[Claims, lines 26–37](history-proposal.txt#L26) · [Conflict evidence, line 84](history-proposal.txt#L84) · [Security discussion, line 134](history-proposal.txt#L134)

Two readers at the same index under the same root and application can compare authenticated commitments. Different values establish disagreement. Two readers at indices 4 and 7 normally have different commitments even on the same history. Comparing those two values alone establishes nothing about a fork.

A useful narrower claim follows from the construction. Once two checked histories differ in document digest, address or predecessor, a later common commitment would require a collision in the framed step hash, or a collision in the document digest hiding the original difference. This reasoning assumes that each reader preserves its checkpoint and verifies every transition or bridge. It covers the committed fields. A reader who discards a checkpoint and adopts a new one has lost this assurance.

**Recommended change.** Define three comparison results. Equal or verifiably extended histories agree through the common prefix. Incompatible signed statements at a common index establish conflict. Missing or unverifiable evidence leaves the comparison inconclusive. At unequal heights, obtain authenticated evidence at a shared index or verify the extension from the earlier checkpoint. An untrusted source’s failure to supply a matching bridge cannot establish signer fault.

For a direct conflict, retain both signed packages, their documents and the trusted root and application. When a conflict depends on the order of hidden addresses, also retain the matching skip sequence. In general, the two endpoints alone cannot reproduce that order check. The example’s record 8 returns `gap` without the intermediate entry and `conflict` with it.

[SUNDR §3](https://www.scs.stanford.edu/~dm/home/papers/li:sundr.pdf) provides a useful comparison for histories that cannot rejoin. Its setting involves an untrusted server and clients that sign operations. Cylor’s signer can itself create competing histories. For large gaps, [RFC 9162 §2.1.4](https://www.rfc-editor.org/rfc/rfc9162.html#section-2.1.4) describes how a separate Merkle log can prove prefix consistency. Each document’s signature remains a separate check.

### 4. Medium priority — specify how to decode and process skip entries

[Skip format, lines 54–62](history-proposal.txt#L54) · [Catch-up loop, lines 185–195](history-proposal.txt#L185) · [v3 address checks](cylor-xmss-spec.md#verify)

The prototype accepts Python pairs. It has no decoder for the advertised byte format. The ordinary v3 verifier checks each signed address digit. That check does not run for skipped entries.

Specify exactly `k − n` entries, each containing `d` big-endian 32-bit digits below `b` and one 64-byte digest. Check length, arithmetic bounds and strict address order, including the endpoints. A complete history starting at zero requires `k ≤ ordinal(a[k])`. A bridge from the last accepted address must have room for every intermediate address and the final record. Define how impossible signed claims, malformed untrusted input, and absent evidence differ. Check the signed endpoint commitment before attributing any ordering conflict to the signer.

The loop builds `trail + [address]` on every iteration. For a gap of `m` records that copies a quadratic number of references. A streaming implementation can keep the running commitment, previous address, index and an order flag. Preserve the original bridge separately if it may be needed as evidence.

At three levels the bytes transferred scale as `76 × m`. A million skipped records cost 76 MB. Retaining one skip entry for every position in a full `0x22` root costs **608 GiB** before indexing and replication. This is an archive cost across the root’s histories. A reader checking only direct successors can keep a small checkpoint.

### 5. Medium priority — make the publication and recovery invariant explicit

[Signer state, lines 88–94](history-proposal.txt#L88) · [v3 reservation rules](cylor-xmss-spec.md#6-state-rollover-and-failures)

Use one committed logical record per `(root, app, k)`. The proposal’s instruction to release one document per `X[k]` is weaker in isolation because `X[k]` changes with the predecessor. A retry that changes the address also changes the history even when the document is identical.

Keep the exclusive physical reservation before XMSS signing. Commit the new history head, the exact retransmittable package, and the skip entry or recoverable document bytes together before release. The detached package alone does not carry the digest needed to rebuild the skip entry. Keep the history context reserved across all interfaces using this root.

Exercise three recovery points before deployment. A crash after reservation consumes the physical position. A crash after signing but before commit must leave the unpublished result inaccessible. A crash after commit but before delivery must allow the exact package and skip entry to be recovered. The example uses explicit addresses and has no durable storage backend. [RFC 10033 §4](https://www.rfc-editor.org/rfc/rfc10033.html#section-4) describes state management requirements for stateful hash signatures.

### 6. Design decisions to settle before publishing the format

- **Versioning.** The earlier draft and this revision both use `history-message-v1`. They calculate genesis and subsequent commitments differently. If any earlier records were retained, bind a distinct revision to the signed context. Otherwise designate one definitive test vector before distribution.
- **Privacy.** Identical document bytes yield the same exposed digest across applications and roots. Where that reveals sensitive information, include fresh randomness in the signed document and keep it out of the skip entry. A public digest allows readers to check guesses.
- **Exhaustion.** The 48-byte index can represent the last document of the largest profile. Its successor needs the separate exhausted state described in the proposal. Other applications and abandoned positions can exhaust the physical root earlier.

## Proof scope and originality

A clean build of the existing Lean project passed. The [honest signer model](../security/lean/Cylor/Scheme.lean#L79) assigns a single input to each physical position. The [composition](../security/lean/Cylor/Unforgeable.lean#L257) and [address](../security/lean/Cylor/Unforgeable.lean#L279) theorems relate accepted v3 records to issued messages or an XMSS forgery. They do not describe application history, publication after a crash, skipped entries or checkpoint adoption.

For direct succession, the argument additionally needs a trusted checkpoint and the signer’s publication invariant. Binding two possible histories to different commitments relies on collision resistance. Checking untrusted openings of a fixed history also relies on the binding of the hash steps. The identity of the party supplying the data alone does not establish which hash assumption is sufficient. A quantum proof would need to state who selects the documents, commitments and openings. The prototype establishes no numeric quantum security level. [NIST SP 800-208 §5, footnote 5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25) excludes the RFC 8391 SHA-512 parameter sets used here from that recommendation.

The novelty assessment remains **partly**. [Hierarchical hash-sequence signatures](https://eprint.iacr.org/2014/689) and [authenticated append-only sequences](https://arxiv.org/abs/cs/0302010) have prior art. Cylor’s particular integration of per-slot disclosures, XMSS certification and per-application history is the narrower contribution worth describing. The forward history calculation would also work with authenticated positions alone. The independent reverse chain still needs a separate application use case.

## Verification record

| Check performed | Result |
|---|---|
| Run the proposal’s embedded Python example | Seven records passed and the full printed `C7` matched |
| Independently encode the frames, call the existing v3 verifier and recompute the seven commitments | All matched |
| Check each of the seven records against every applicable starting checkpoint | 7 direct and 21 bridged transitions produced the expected head |
| Remove the bridge for each of those 21 catch-up cases | All returned `gap` |
| Check older records on the original history and check each record standalone | 28 stale checks and 7 standalone checks matched the table |
| Interleave two three-record application histories and one plain v3 document using a new test root and ordinary sequential signing | Both histories advanced independently on profile `0x00` |
| Check package, frame and skip size arithmetic for all 256 profiles | All matched. The `0x22` package is 28,249 bytes, an increase of 112 bytes or 0.40% |
| Rebuild the v3 Lean project in a temporary directory without its build cache | Passed |

The arithmetic check did not generate keys for all 256 profiles. The additional checks used the repository’s XMSS model. This review did not validate a production state service, a separate XMSS implementation or a quantum security reduction.

### Reproduce the status discrepancy

Run the [proposal’s example](history-proposal.txt#L140) with these lines in the same Python session after its assertions. The example already creates all referenced records.

```python
assert states[4][1] != forked[1]
print(check(*rows[3], states[4])[0])  # stale
print(check(*other3, states[4])[0])   # stale, despite a different signed record 3
print(check(*other4, states[4])[0])   # conflict
for k, row in enumerate(rows):
    for n in range(k + 1):
        assert check(*row, states[n], skip[n:k]) == ("linked", states[k + 1])
```
