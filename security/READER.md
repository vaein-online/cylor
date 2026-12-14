# Reader coverage after restart

A checkpoint with count 7 and commitment `C[7]` can describe any of these
readers of the [public example](../docs/cylor-xmss-history.md#what-a-reader-learns).

| Accepted signatures | Adopted at | Skipped ranges | Verified prefix | Complete |
|---|---|---|---:|---|
| 0 through 6 | — | — | 7 | Yes |
| 0 through 3, then 6 | — | [4, 6) | 4 | No |
| 6 only | 6 | — | 0 | No |

All three can check the same next direct successor. Only the first can
accept it with `requireFull`. For a new full audit, replay the signed
records from genesis in a separate reader and compare authenticated heads.

## Using the transition

Fix one [Reader.Config](lean/Cylor/Reader.lean) for a revision 2 reader.
Pin the public key, application bytes, archive policy and genesis commitment.
Start at `initial` or `reopen cfg stored`. Pass the exact document and package
to `receive cfg checkpoint record options`. It returns the new checkpoint
and a decision. The head stores the successor of the last physical ordinal,
so zero represents the genesis ordinal of −1.

The caller supplies two trusted local functions.

- `verify` returns no endpoint or the endpoint derived from successful v3
  verification under the pinned key and revision 2 context. It must bind
  the document, package, signed index, predecessor, derived commitment and
  physical ordinal. The reader checks genesis and rejects an index above
  that ordinal before consulting the checkpoint.
- [`History.checkBridge`](lean/Cylor/Bridge.lean) checks a supplied bridge
  across a positive gap with enough physical space. It distinguishes
  malformed bytes, a commitment mismatch,
  authenticated disorder and success. The reader checks contradictions
  visible from the endpoints first. A conflict carries both exact records
  and includes bridge bytes only when they establish the order violation.

Only `linked`, `bridged` and `adopted` advance. Save the new records and
coverage atomically. Log returned conflict evidence separately. The
[decision proofs](lean/Cylor/ReaderRules.lean) cover fresh-only adoption,
the full-audit guard and preservation of the entire checkpoint on rejection.
The Python exception for invalid adoption options corresponds to the pure
decision `adoptionError`.

## What the proofs cover

The [coverage proofs](lean/Cylor/Coverage.lean) use a trace of individually
verified records accepted as new heads, newest first. A rejected input,
a comparison or a skip entry contributes nothing to this trace.

- `reachable` relates the executable reader to its trace for every finite
  input stream. `Represents.coverage` says that the indices below the head
  outside the adopted and skipped ranges are exactly those in the trace.
  `prefix_exact` identifies the first index outside that coverage.
- `complete_iff` gives the exact chronological index sequence from zero
  through count minus one. `signed` derives the predecessor commitment and
  strictly increasing physical addresses at every step. `signature_at`
  identifies the successful verifier call for the record at each index.
- `permanent` preserves the coverage of every passed index through arbitrary
  future inputs, including late arrivals. `incomplete_stays` rules out a
  silent upgrade after adoption or a bridge.
- `past_verdict` compares logical heads at a retained index. Equal heads
  give `stale`, different heads give `conflict`, and missing evidence gives
  `old`. Compact mode keeps the latest record. Archive mode keeps every
  accepted record, including those after gaps.
- `save` retains the scope, signed records and coverage. `reopen` checks
  scope and reconstructs endpoints by inspecting the retained records.
  `reopen_exact` and `Stored.resume` recover the same checkpoint and allow
  continuation of the same trace. In compact mode the proof trace stays
  outside the store.
- The [native reader program](HISTORY.md#reader-storage) requires a
  confirmed save before installing a candidate and reporting acceptance.
  An unconfirmed save closes the reader. `resume_unconfirmed` shows that
  the restored checkpoint represents the trace of whichever image survived.

These results assume the latest intact checkpoint from the correct reader.
Rechecking signatures cannot detect a restored snapshot or fabricated gap
metadata. The [storage contract](BACKEND.md) describes the separate
durability, rollback and ownership requirements. The proofs are conditional
on the local verifier and bridge checker. They imply no signature for a
skipped document. [What an accepted history proves](ACCEPTED.md) connects
each covered index to the v3 signer and keeps that limit.

## When a digest call fails

Stop on the error. A failed comparison supplies no evidence. A failed
delivery supplies no decision or checkpoint to save. The native reader
closes on that exception. Reopen it from the shelf. A failed restart
returns no reader, even if it has already checked some of the archive.

For the same pin and inputs, [Lean proves](lean/Cylor/ReaderFailure.lean)
that `History.compare`, `Reader.receiveM` and `Reader.reopenM` each fail
as a whole or return exactly what the run without failures returns. This
includes the decision, any conflict bytes and the entire checkpoint.
A completed restart can refuse an image. In the option model that is
`some none`, distinct from the outer `none` for a digest failure.

| Theorem suffix | Provider | Guarantee |
|---|---|---|
| `_failing` | Fails or answers according to the input | Failure or the exact result |
| `_throwing` | Has state and errors, as in `IO` | From every state, an error or the exact result |
| `_failAt` | Fails only call `n`, counting both hashes from zero | Failure exactly when the ordinary run makes more than `n` calls. Otherwise the same result and call count |

The numbered calls start at each operation. Pinning the key and hashing
genesis have their own proofs, `pin_related` and `initialHead_related`.
`receive_eq` and `reopen_eq` connect the successful runs to the reader
above under its pinned scope and genesis.

**Limits.** Each successful call must give the modelled digest. The
reader has one provider and cannot detect a wrong answer. The
[native binding and runtime](README.md#what-the-executable-trusts)
remain trusted. The state in `_throwing` belongs to the provider and can
change on error. The proof concerns returned values. The driver must
propagate a digest error without resuming the program or writing to the shelf.

## Reproduce the comparison

Run `make -C security lean` from the repository root. To run just this
comparison after building the Lean library, use
`python3 -B security/model/test_reader.py`.

The [test](model/test_reader.py) uses the real Python v3 verifier for
the public fixture and passes authenticated ordinals or failure, binary
packages, documents and SHA3-512 results keyed by complete input frames to
the [Lean driver](lean/CheckReader.lean). Lean decodes authenticated packages,
checks the addresses, computes commitments and folds the supplied bridge
bytes. The independent [SQLite reader](model/history_store.py) supplies
the expected observations.

All 28 intervals run under both policies. The 678 observations include 120
reopens and compare verdicts, complete heads, adoption, gaps, prefix lengths,
completeness, retained records and conflict evidence. Cases include multiple
gaps, signed alternatives, invalid packages, contradictory endpoints and
authenticated disorder. The driver also rejects a changed key, application
or archive policy on reopen.

For [the native reader on real signatures](HISTORY.md#what-the-tests-check),
run `make -C security crypto`. Its test driver also checks the shelf
after a digest error.
