# Linking signed documents in Cylor XMSS

**History revision 2 · 12 December 2026 · Research protocol over Cylor v3**

A reader can check that the next signed document continues the last one they accepted. If documents are missing, the reader can verify their positions and digests against a later signed commitment. **Only a reader who has checked every document signature from genesis can report a complete signed prefix.**

The [history model](../security/model/history.py), [publisher and reader](../security/model/history_store.py), [tests](../security/model/test_history.py) and [Lean proofs](../security/lean/Cylor/History.lean) implement or check the changes from the [design review](cylor-xmss-history-review.md). The [v3 public key and signature algorithm](cylor-xmss-spec.md) are unchanged.

## What a reader learns

Suppose Alice and Ben have each checked records 0 through 3. Alice checks 4, 5 and 6 individually. Ben receives record 6 and two 76-byte entries describing 4 and 5.

| Reader | Result at record 6 | Verified signatures | Commitment |
|---|---|---|---|
| Alice | `linked` | 0 through 6 | `C[7]` |
| Ben | `bridged` | 0 through 3, and 6 | `C[7]` |
| A new reader who explicitly starts at 6 | `adopted` | 6 only | `C[7]` |

The three commitments agree. Only Alice has a complete signed prefix. Ben has verified an ordered sequence of claims about the missing records. A signer can calculate those claims without creating individual signatures. The new reader has no evidence about the earlier history.

By contrast, an unused physical position need never represent a missing document. Consecutive records can occupy `(0,1,0)` and `(0,1,2)` when another application or an interrupted reservation consumed the intervening position.

### Try the two reading modes

Run this example from the repository root on a Unix system with Python 3.10 or later. It uses a temporary directory and a fresh, disposable test root.

```sh
(
cd security/model || exit 1
python3 -B - <<'PY'
import multiprocessing
import secrets
from pathlib import Path
from tempfile import TemporaryDirectory
from history import History
from history_store import Publisher, Reader

multiprocessing.set_start_method("fork")
app = b"receipts"
with TemporaryDirectory() as directory:
    work = Path(directory)
    with Publisher(work / "publisher", secrets.token_bytes(64), 0x22, create=True) as p:
        h = History(p.pk, app)
        rows = [p.publish(app, i, f"receipt {i}".encode()) for i in range(7)]
        bridge = b"".join(p.recover(app, i)[1] for i in (4, 5))
    with Reader(work / "alice", h, create=True) as alice, Reader(work / "ben", h, create=True) as ben:
        for row in rows:
            assert alice.receive(row, require_full=True) == "linked"
        for row in rows[:4]:
            assert ben.receive(row) == "linked"
        assert ben.receive(rows[6], bridge) == "bridged"
        assert alice.head == ben.head
        print(alice.checkpoint().complete, ben.checkpoint().skipped)  # True ((4, 6),)
PY
)
```

## Construction and wire format

A signing root has one physical allocator, shared by all its applications and ordinary v3 uses. Each pair of a trusted root and an exact application context `app` has its own history. Document numbers `k` start at zero and advance by one per commit. Addresses `a[k]` increase strictly within each history. The v3 disclosure chains still link positions inside each slot. This additional chain runs forward across the entire application history, including XMSS key changes and rollovers.

Use `H = SHA3-512`, v3’s [length-delimited framing and path encoding](cylor-xmss-spec.md#3-canonical-encodings-and-primitives), literal ASCII labels, and a 48-byte unsigned big-endian index `U384(k)`. The caller supplies `PK`, `app` and the exact document bytes `M[k]`. The signer reserves the address under [v3 §6](cylor-xmss-spec.md#6-state-rollover-and-failures). The reader obtains that address from successful v3 verification.

```text
R      = H(F("root", PK))
C[0]   = H(F("history-init-v2", R, app))

X[k]   = F("history-message-v2", app, U384(k), C[k])
sig[k] = CylorV3.Sign(X[k], M[k])
E[k]   = H(F("history-document-v2", R, X[k], M[k]))
C[k+1] = H(F("history-step-v2", R, path(a[k]), X[k], E[k]))

package[k] = U384(k) || C[k] || sig[k]
skip[k]    = path(a[k]) || E[k]
```

The signed context binds the revision, application, index and preceding commitment. The step commits to the address and document digest, independent of the particular signature encoding. Each skip entry omits the document and its signature. The next signed commitment authenticates the sequence of claims.

**Compatibility.** Revision 2 of the history extension runs on Cylor v3. The earlier experiments used `history-message-v1` with incompatible commitment rules. Pin the expected protocol and keep any experimental records with their original verifier. Never retry a failed history check as a plain v3 check or reset the physical allocator when changing applications or revisions. The publisher reserves both history context labels. The underlying test-only `Signer` must never operate independently on a publisher’s root.

**Privacy.** The document digest includes the root and signed context. Equal documents at different positions or in different histories no longer have a common digest. Readers who know the context can still test guesses. For sensitive, predictable content, `randomized_document(body)` constructs `F("history-randomized-v2", random32, body)` with 32 fresh random bytes. Make it once, sign and retain those bytes as the exact document, and withhold them from readers who receive only skip entries. Randomization provides no encryption.

## Reader rules

The [reader](../security/model/history_store.py) pins the key, application, revision and archive policy when creating its store. Start with `Head(0, C[0], -1)`. A head contains the next logical index, current commitment and last physical ordinal. Evaluate an address as a base-`b` number using the trusted width. The separate checkpoint metadata records any adopted start and skipped half-open ranges `[start, end)`.

1. Require the exact package size. Parse the index and commitment, reconstruct `X[k]`, then verify the signature under the trusted v3 key on the supplied document. A bad framing, signature, context or genesis at index 0 gives `invalid`. A signed `k > ordinal(a[k])` gives `impossible`. There are too few positions for that many preceding records.
2. If the reader has already passed `k`, compare with the retained record at that index. The most recent signed record is always retained. Equal logical heads give `stale`. Different heads give `conflict`. An earlier index without retained evidence gives `old`, with consistency unknown.
3. A fresh reader receiving a later record without a bridge reports `authentic` and keeps its state unchanged. Only an explicit `adopt=True` on a fresh reader can start there. A reader can instead check a bridge from genesis.
4. For a forward transition, the signed endpoints must leave room for every missing address and the arriving address. A direct successor must name the current commitment. A contradiction between the signed endpoints gives `conflict`. Otherwise check any required bridge as described below.
5. Only `linked`, `bridged` and `adopted` advance the head. Persist the new head’s signed record and coverage atomically. With `require_full=True`, any transition that would leave incomplete coverage returns `incomplete` without advancing. Other errors and comparisons also leave the head unchanged. A conflict preserves evidence separately.

`checkpoint().verified_prefix` counts the consecutively checked signatures from zero. `checkpoint().complete` means that count equals the head’s count. It says nothing about later unpublished or undelivered records. A subsequent direct link leaves earlier omissions intact. For a fresh full audit, replay from genesis in a separate reader and compare authenticated endpoints at the same index. The model does not silently upgrade old gaps when documents arrive late.

Compact readers keep the latest signed record, the origin and gap boundaries, and conflict evidence. Use `archive=True` at creation and reopening to retain all individually checked records. Earlier signed records can then be compared at their original index. Stores with different policies are kept separate.

### Checking a bridge

For a checkpoint expecting `n` and a signed record at `k > n`, a bridge is exactly `skip[n] || … || skip[k−1]`. A width-`b`, depth-`d` profile requires exactly `d` unsigned big-endian 32-bit digits below `b` and 64 digest bytes per entry. Divide the available length by `4d + 64` and require quotient `k − n` and remainder zero. This avoids multiplication overflow and work based on an unverified count.

The checker walks the byte string once. It rebuilds the signed context at each logical index, advances the commitment with the supplied address and digest, and tracks strict order from the old endpoint through the new endpoint. Its additional working space is independent of gap length.

| Evidence | Result |
|---|---|
| Required bridge absent after a previous acceptance | `gap` |
| Incorrect byte count, trailing bytes or out-of-range digit | `bad_bridge` |
| Well-formed entries fail to reproduce signed `C[k]` | `gap` |
| Entries reproduce `C[k]` but violate strict order | `conflict` between signed records, or `impossible` from genesis |
| Commitment and order both check | `bridged` |

An unauthenticated list in the wrong order cannot by itself establish signer fault. If the signed endpoints already leave too few positions, those endpoints suffice without a bridge.

### Comparing readers

Use `History.compare(left, right, bridge)` with the signed packages **and documents** under one pinned root and application. The inputs are signed records, never bare peer-supplied hashes.

| Result | Evidence |
|---|---|
| `agree` | Same commitment and address at a common index, or a verified extension of the earlier head |
| `conflict` | Incompatible signed statements at one index, contradictory endpoints, or an authenticated order violation |
| `inconclusive` | Unverifiable endpoints or insufficient evidence to connect different heights |

Readers at different heights can also compare retained signed records at a common index. Missing data cannot establish a fork. Agreement concerns the committed prefix and conveys no other reader’s audit coverage. A conflict stores both records and, whenever needed to explain the order violation, the exact bridge. Recheck each stored tuple with `history.compare(*evidence)`.

## Publication and restart

The [reference publisher](../security/model/history_store.py) enforces one committed logical record per `(root, app, k)`. Only the next index can be created. Retrying a committed record with the same document returns the stored package even after physical exhaustion. A different document at the committed index is rejected unless the two framed documents [have the same digest](../security/PUBLISHER.md#what-lean-proves).

| Interruption | Durable result |
|---|---|
| Parent position reserved, child certificate never activated | Abandon the entire subtree |
| Bottom position reserved, signing or publication interrupted before commit | Burn the physical position, keep the old logical head and withhold the unpublished package |
| Publication committed, delivery interrupted | Recover the exact package and skip entry, with the new commitment already recorded |

The model reserves each physical position before signing, restores exact active child certificates, and commits the new application commitment, package and skip entry in one database row before returning it. `recover(app, k)` reads the stored pair. Keep the original document separately. Opening a missing store fails. Creation is explicit and refuses to overwrite an existing file.

The local model uses [exclusive SQLite locking](https://www.sqlite.org/pragma.html#pragma_locking_mode) with [extra synchronization](https://www.sqlite.org/pragma.html#pragma_synchronous). Production still needs rollback protection and exclusive ownership across snapshots, clones and hosts for signing state and trusted reader checkpoints. A seed alone cannot establish a safe resumption point. See [RFC 10033 §4](https://www.rfc-editor.org/rfc/rfc10033.html#section-4).

The largest valid index is `2^384 − 1`. Keep terminal state separately from the wire index. The model uses unbounded internal counters and the active slots’ exhausted state. The final physical position can end signing sooner for every application sharing a root.

## Costs and assurance

For profile `0x22`, the key stays at 397 bytes. Each detached package adds 48 index bytes and 64 commitment bytes to the 28,137-byte signature, giving **28,249 bytes**. A bridge costs 76 bytes per missing record. A full set of `2^33` skip entries alone costs 608 GiB. The reference publisher also archives every package for retries. Its storage grows with use. A large independent archive could support [Merkle consistency proofs](https://www.rfc-editor.org/rfc/rfc9162.html#section-2.1.4) at the cost of a different proof format.

The [Lean history theorems](../security/lean/Cylor/History.lean) cover two precise properties for correctly framed inputs.

- `history_binding` compares two equal-length runs with the same domain and starting index. Equal final commitments imply equal starting commitments and equal sequences of address and digest claims, or a collision between two step frames actually evaluated by those runs.
- `document_binding` shows that distinct documents with the same digest in a fixed context yield distinct framed inputs with an equal hash.

The [Lean history verifier](../security/HISTORY.md#decisions-and-bytes) checks the package’s signature on the supplied document under its exact revision 2 context. The [combined proof](../security/ACCEPTED.md) ties a verified record to an invocation in the pinned signer’s log or locates an XMSS forgery in that record.

For the executable publisher, the claims incorporated into the reader’s history below each accepted record match the ledger unless an accepted record contains a forgery or two evaluated step frames collide. Even skipped claims then name signing entries. If Ben receives entry 5 before entry 4, the signature for 6 still verifies, but the reader returns `gap` and incorporates neither claim. With entries 4 and 5 in order, Ben accepts 6 but still holds no signatures for 4 or 5. His signature for 6 alone cannot establish that the publisher committed that row.

The [reference review](../security/ASSURANCE.md) distinguishes those theorems from tests of the Python model, SQLite and the PostgreSQL service. SHA3-512 collision resistance remains an assumption. No delivery guarantee or concrete quantum level follows. [NIST SP 800-208 §5, footnote 5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf#page=25) excludes the RFC 8391 SHA-512 parameter sets used here. The [review’s prior-work assessment](cylor-xmss-history-review.md#proof-scope-and-originality) still applies.

## Reproduce the results

From the repository root, run the [12 history checks](../security/model/test_history.py) or the full suite.

```sh
make -C security history
make -C security check
```

The history suite uses Python 3.10+ and SQLite. The full suite also uses the repository’s Lean toolchain. Tests cover every direct and bridged interval of the example, same-index conflicts, comparison evidence, persistence, mixed applications, incomplete publication, exclusive access, privacy and exhaustion. They check size arithmetic across 256 profiles. Only selected profiles generate keys.

The public test seed is SHA-512 of the ASCII bytes `Cylor history revision 2 public example`. Use profile `0x22`, application `history demonstration`, and documents `record 0` through `record 6` in ASCII. The test-only addresses are `(0,0,0)`, `(0,0,1)`, `(0,0,1023)`, `(0,0,1024)`, `(0,0,2047)`, `(0,1,0)`, `(0,1,2)`.

```text
C[0]              876ba641f84c5c83413bd0f431df6d2786ce68861e22b94ef1bcdf54d057a784c24fd4f9685254bdf1b5b0a638bd48b0f342809293b1d146b0c59585b2e40a90
SHA512(package[0]) 24e2b0fcc1625591ee84908a425fbc42c69ecbdaca12b66f6a7846644be157e574e8b9e148169c8852f2f1f3075335fe25b4ec8a4f3e88facf1e0382b49d3c51
C[7]              b1228b21fcb7a7b8335b7017d46f991298dd425349ebcf02ca7f7f26a14e24806844a63ff3116e7b0c9ab238951e02868a4b91875ff157250fcdc80212410317
```
