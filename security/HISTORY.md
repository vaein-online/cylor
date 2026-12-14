# History revision 2 on real signatures

```sh
cd security/lean/crypto && lake build checkHistory
printf '%s\n' generate open \
  'publish 6c6564676572 0 6669727374' \
  'publish 6c6564676572 0 6669727374' \
  'publish 6c6564676572 0 6f74686572' \
  audit | .lake/build/bin/checkHistory 0 "$(head -c 64 /dev/urandom | xxd -p -c 64)" | cut -c1-40
```

```
0 key 0000000300074c4a5bf3820324c6c37bb9      a new root, profile 0x00
0 opened 1 0
2 package 000000000000000000000000000000      record 0 of "ledger": signed, checked, filed
0 package 000000000000000000000000000000      the same request again: the stored bytes
0 conflict                                    another document for index 0
0 audit ok 8 3                                the run, replayed on the proven machines
```

The first number counts XMSS signatures made or verified. The retry and
the conflict make none.

In Lean the same two requests, and a reader for them:

```lean
let .ok publisher ← Host.HistoryPublisher.open hashes store ledger p seed | …
match ← publisher.publish app k document with
| .package bytes => …   -- U384(k) || C[k] || sig[k], committed before it is returned
| .conflict => …        -- index k holds another document
| .refused => …         -- k is not the next index, or a field is too long
| .exhausted => …       -- every position is spent, nothing was signed
| _ => …                -- the publisher is closed or busy

let some reader ← Host.HistoryReader.create hashes shelf publicKey app archive | …
match ← reader.receive ⟨document, package⟩ { bridge := skipped } with
| .decision (.accept kind _) => …        -- linked, bridged or adopted: the head moved
| .decision (.reject reason) => …        -- nothing changed
| .decision (.conflict evidence) => …    -- kept, and `Host.compare` reproduces it
| .storageError => …                      -- an unconfirmed checkpoint save requires a fresh reader
| .closed => …                            -- closed or busy
```

The [host](lean/crypto/CylorHistory.lean) drives the
[publisher program](lean/Cylor/Publishing.lean) and the
[reader program](lean/Cylor/Reading.lean). Bytes are those of
[history revision 2](../docs/cylor-xmss-history.md#construction-and-wire-format).

## What you write

| You supply | Operations | Contract |
|---|---|---|
| [`Store`](SIGNER.md#what-you-write) | `create`, `acquire`, `owns`, `commit` | The signer's branch, as for plain v3 signing. |
| `Ledger` | `view app k` | The number of rows of `app`, its row `k` and its newest row, read together. |
| | `append generation app row` | Add the row as record `row.k` for the current owner. `acknowledged` only when durable, `fenced` when another generation owns the root, `uncertain` otherwise. |
| `Shelf` | `create image` | Store a new reader's first image. `false` when the shelf already holds one. |
| | `save image` | Replace the reader's stored records and coverage. |
| | `keep evidence` | Append one conflict tuple. |

Each operation is atomic. A shelf write answers `true` only when it is
durable. After `false` it may or may not have landed. The ledger shares
its owner generations with the store. The history bench uses storage in
memory. The [local research store](LOCAL.md) runs the same interfaces
across process restarts. It cannot detect a restored snapshot.

Three more operations need nothing from you.

- `publisher.plain context document` gives an ordinary v3 signature at the
  next position of the same allocator. A context in either history
  namespace is refused before anything is reserved.
- `publisher.recover app k` returns the committed package and skip entry.
  A closed publisher reads nothing. A read that throws closes it.
- `History.randomized random body` frames a predictable document with 32
  random bytes. You draw the bytes, sign the result as the document and
  keep it for retries. No signing or reading operation adds or removes
  this frame.

## What one request does

**Publish.** `Program.publish` names one effect at a time. Each answer
selects the next effect. The driver `HistoryPublisher.drive` runs that
effect and passes the answer back. Only the signer selects an address.

| Step | Native code | Proven rule it runs |
|---|---|---|
| 1 | read `ledger.view app k` | `publish_order` uses the view of the current archive. |
| 2 | `Publisher.admitM`: stored package, `conflict`, `refused`, or the request to sign | `submit_publish`: the branch of `Publisher.step`. `retry`: no reservation on that branch. |
| 3 | `Session.sign ⟨X[k], document⟩` | `admitted_request`: the context names index `k` and the application's head. The [signer](SIGNER.md) reserves, then calls XMSS. |
| 4 | `V3.verify` on the signature must return the reserved address | `publish_order` requires that answer for this request and the exact released bytes. |
| 5 | `Publisher.rowM`, then `ledger.append` | `rowM_eq`: the row of `makeRow`. `atomic_commit`: both uncertain outcomes stop. |
| 6 | reply with the package of the row just filed | `exact_delivery`, `published_only_after_commit` |

A retry ends at step 2. This includes a retry after an uncertain append
that landed. The first attempt returned no package, and the new owner
can return the stored one without signing again.

A publisher runs one request at a time, from the first read to the
reply. `publish`, `plain` and `recover` answer `closed` while another
request runs, so a later request never files its row first. Taking the
publisher is one atomic exchange, also between threads.

Any reply other than a package, `conflict`, `refused` or `exhausted`
closes the publisher. So does an exception at any step. A reserved
position stays spent. A new owner reads the ledger first, so a row that
landed is returned and never signed again.

**Receive.** `Reader.Program.receive` takes the reader before reading its
checkpoint. `HistoryReader.drive` performs each operation it requests.

| Step | Native code | Proven rule it runs |
|---|---|---|
| 1 | `History.endpoint`: decode the package, rebuild `X[k]` from its own index and commitment, call `V3.verify`, hash `E[k]` and `C[k+1]` | `endpoint_verified`: an endpoint exists only if that one call accepted, and its ordinal is the returned address. |
| 2 | `Reader.receiveM` with that check and the bridge walk. The bridge is a byte array, read once and in place. It is copied only into the evidence of a conflict. | `receive_eq`: it is `Reader.receive` on `packageReader`. |
| 3a | On acceptance, call `shelf.save` with the candidate's records, scope and coverage. | `receive_order` requires confirmation of this exact image before installation and the acceptance reply. |
| 3b | On conflict, call only `shelf.keep`. On rejection, write nothing. | `conflict_order` and `reject_order` preserve the checkpoint. |

Both writes can answer `false`. Either gives `storageError`. After an
unconfirmed save, the reader closes. Every later `receive` answers
`closed` and `current` returns `none`. Open a fresh reader from the shelf.
After an unconfirmed evidence append, the tuple may or may not be on
the shelf. The checkpoint is still current and the reader stays open.
While another request holds the reader, `receive` and `current` also
answer `closed` and `none` respectively.

The disclosure chain of a record and the entries of a bridge are walked
in loops. `Host.verifier` and `Host.checks` write the two checks out for
`IO` so that the compiler produces those loops, and each equals the
proven definition by `rfl`. A check built inside polymorphic code runs
the same rules by recursion and overflows the stack on a long walk.

`Host.compare` is `History.compare` with the same verifier. Restart is
`Reader.reopenM`, which is `Reader.reopen` by `reopen_eq`: every kept
record is verified again under the pinned key, application and archive
policy.

If a digest call fails, stop and propagate the error. The
[reader proofs](READER.md#when-a-digest-call-fails) cover comparison,
delivery and restart under a provider that can fail.

## What Lean proves

The [audit](lean/ProofAudit.lean) pins these. They hold for every v3
profile and for deterministic hashes.

### Publication

- [`publish_order`](lean/Cylor/PublisherEffects.lean) covers every run of
  `Program.publish`. If an append is attempted, the trace is exactly a
  read, a signer session, verification and that append. The last signer
  output is the row's signature. The verifier returned the reserved
  address for that signature on the admitted request. Only an acknowledged
  append can return the new package. With no append, a package reply
  requires a read alone and equals the package already at that index.
- [`signing_steps`](lean/Cylor/PublisherSigning.lean) translates the signer's
  inputs into `Publisher.step` commands. A reservation becomes a submission
  when the write outcome is known. Each child activation finishes one
  call and continues with the same request. An interrupted call still
  counts as an invocation. The bottom call leaves the publisher waiting
  to file even though the signer is already idle.
- [`publish_steps`, `plain_steps` and `recover_steps`](lean/Cylor/PublisherEffects.lean)
  match each request to the abstract machine from any loaded branch.
  [`replay`](lean/Cylor/PublisherReplay.lean) composes them from key
  generation through stops and restarts. One command list gives the
  entire archive, stored branch, ready or stopped state and client
  reports. The XMSS calls match `Signer.run` on the same signer inputs,
  in order. The abstract machine represents host errors by stopping
  without a client report.
- `Exec` interprets the program with a current ledger view, deterministic
  hashes and a verifier parameter. Use `V3.verify` under the stored key
  for the native check. For an uncertain write the trace records which
  value survived. The program sees only `uncertain`. As in the bench,
  the trace includes the logical signer's stop and recovery inputs even
  when the closing host never learns which write landed.

### Reader storage

The [effect proofs](lean/Cylor/ReaderEffects.lean) interpret the same
program as the driver. `execute` records the effects in order, the final
reader and shelf state, and the reply. The trace distinguishes a lost
write from a lost answer. The program sees just the shelf's Boolean.

- `receive_order` starts from either an installation or an acceptance
  reply. Both require the same sequence. Take the reader, read the
  checkpoint, run `receiveM`, confirm `save` of its exact candidate,
  install that candidate, release the reader and return that decision.
  `save_confirmed` gives the resulting reader and shelf.
- `save_unconfirmed` ends at the save in both durable outcomes. There
  is no release. `closed_requests` shows that either subsequent request
  stops at the failed take, leaving the reader closed without reading
  its checkpoint. `current_open` gives the checkpoint on a successful take.
- `reopen_order` installs only the result of a successful `reopenM` on a
  fresh reader. `resume_unconfirmed` starts with a checkpoint representing
  the accepted records and its image on the shelf. If the save was lost,
  restart recovers that checkpoint. If it landed, restart recovers the
  candidate, which represents the trace extended by the accepted record.
  The proof uses the full trace to establish [coverage](READER.md#what-the-proofs-cover)
  even when the compact reader keeps only the newest record.
- `Program.receive_frame`, `receiveM_frame` and `reopenM_frame` let the
  driver pass the pinned scope and genesis separately from the two checks.

### Decisions and bytes

Proofs are in
[`Packages.lean`](lean/Cylor/Packages.lean),
[`Receive.lean`](lean/Cylor/Receive.lean) and
[`Admission.lean`](lean/Cylor/Admission.lean).

- **No second way in.** `endpoint_verified` and `inspect_verified`. A
  record is accepted, by a reader or a comparison, only if `V3.verify`
  accepted the package's own signature bytes, on its exact document, under
  the revision 2 context of the index and commitment written in that
  package. A signature that verifies under another context, such as an
  ordinary v3 context or the first draft's, gives no endpoint.
- **Addresses come from verification.** `verify_address`. The history
  verifier accepts only at the address that `V3.verify` returned.
- **The reader is the proven reader.** `receive_eq` and `reopen_eq`. The
  native reader's decision and next checkpoint are those of
  `Reader.receive` on `packageReader`, so the
  [coverage theorems](READER.md#what-the-proofs-cover) apply.
  `packageReader_inspect` shows that its verdict on each record is that of
  the comparison's `inspect`.
- **The reader meets the acceptance contract.** `verifier_backs` and
  `pinned`. For the key bytes of an honest signer, what the history
  verifier accepts on real bytes is what the verifier of spec §5 accepts on
  the decoded records. This was the open obligation of
  [an accepted history](ACCEPTED.md#proved-assumed-estimated). Every
  statement there that takes a `Pinned` reader now holds for
  `packageReader`.
- **The publisher's decisions are the proven ones.** `submit_publish`,
  `admitted_request`, `submit_plain` and `rowM_eq`, as in the table above.
  With a [fallible digest provider](PUBLISHER.md#when-a-digest-call-fails),
  admission and row construction each fail or give that exact result.
- **Randomized wrapping is exact.** `randomized_inj`. The wrapped
  document determines the random bytes and the body.

## What the tests check

[`test_packages.py`](model/test_packages.py) drives the
[bench](lean/crypto/CheckHistory.lean). `make packages` runs all five
scenarios. `make crypto`, which CI runs, has the three short ones.

| Scenario | Runs in | Root | What is compared with Python |
|---|---|---|---|
| `fresh` | `crypto`, `packages` | A random seed, profile `0x00` | Every package and plain signature, byte for byte, across two applications. Retry, conflict and refusal without a signer call. Refused contexts in both history namespaces. Each lost write of a row or a reservation, a failed read, a failed verification, a replaced owner, and the restart after it. Three requests made while a row is being filed, all answered `closed`. Two threads reading 100,000 times each, after which the publisher still answers. Readers: full audit, a bridge, adoption, an unconfirmed save that was lost and one that landed, a second reader on a used shelf, restart under another scope. |
| `intervals` | `packages` | The [public vector](../docs/cylor-xmss-history.md#reproduce-the-results), signed by Python | All 28 intervals: a reader that holds records 0 to n − 1 receives record k, without a bridge, under a full audit and with the bridge. |
| `public` | `crypto`, `packages` | The same | Alice, Ben and a new reader at the same head with different coverage. One thread offering a record while another reads the checkpoint, 100,000 times each, after which the reader still answers. Conflict tuples replayed in Lean and Python. Inconclusive comparisons. Malformed bridges and packages. |
| `deep` | `crypto`, `packages` | Made-up trees, as in the [verifier's tests](VERIFY.md) | A record at position 8,191 of profile `0x04` and a bridge over 4,000 records, each on a 256 KiB stack. `make packages` adds position 65,535 of profile `0x07` and a bridge over 60,000 records. |
| `vector` | `packages` | The public vector's seed, signed by Lean | The seven packages, eight commitments and seven skip entries, and the three published hashes. Far positions are reached by burning. One plain signature takes position `(0, 1, 1)`. |

Before the bench shelf returns from a save, it checks that the reader
still holds the prior checkpoint and that a competing `current` sees
nothing, even when the write has landed.
In `fresh`, both unconfirmed save outcomes block a checkpoint read and
a second delivery makes zero verification calls. A stale record leaves
the next write fault pending. The test then loses an evidence append
and loses the answer to another, checking the live reader and the
surviving evidence against Python.

The verification fault changes the second XMSS message hash of a
single-level publish. The signature was released, but the publisher
closes with no row. After restart the same request signs at the next
position.

Four checks run alongside.

- **Replay.** The bench records each signer input and each row write as a
  command of the abstract publisher. `audit` replays them through
  `Publisher.step` and `Signer.run`. The replies, the rows and the stored
  branch must be those of the native run.
- **One verification.** Each `receive` reports its XMSS verifications. A
  record costs one per level and never more.
- **Publisher digest errors.** In `fresh`, Python supplies exact SHA3-512
  inputs to fail once. Failure at genesis spends nothing. Failure at the
  commitment for record 6 leaves position 14 spent and the row absent.
  After restart the publisher signs at 15. Failure while admitting a
  retry leaves that row intact. Each error closes the publisher and
  returns no signature or package.
- **Reader digest errors.** On copies of the same shelf, `public` fails one
  call at a time during comparison, a delivery across five skip entries,
  a delivery that would store conflict evidence and a two-record restart.
  It tries the first, middle and last calls, including those of the walk
  itself. Restart also covers pinning and genesis. Each error must escape
  immediately with zero writes and unchanged checkpoint and evidence.
  One call past the end, the entire result and shelf must match the
  ordinary run.

The rejected legacy context is checked three ways. The signature verifies
as ordinary v3 under its own context. Wrapped as a package, the reader
answers `invalid` after one verification. No XMSS message hash of that
call contains the legacy context, and one contains the revision 2 context.

## What is not proved

- **Limit.** Replay, faults and overlap tests cover the IO drivers and
  signer tap because executing the effects depends on the runtime.
  The driver must perform each requested operation once in order, return
  its actual answer and stop on an exception. Taking and releasing a
  reader rely on atomic `IO.Ref.swap` and `set`. Only the holder may
  access the checkpoint.
- **Limit.** Keep step 4 as a runtime check. The order proof must cover
  even a signature that fails verification, so it assumes no guarantee
  of success from the signer.
- The native run [trusts successful digest answers](README.md#what-the-executable-trusts)
  and the contracts of `Store`, `Ledger` and `Shelf`. A reader needs
  exclusive control of its shelf. Writes must be atomic, a confirmation
  must mean the supplied bytes are durable, and restart must supply
  the latest intact image. Reauthentication cannot detect rollback.
  Digest failures and
  [protected storage](BACKEND.md)
  have separate checks and obligations.

## A difference in `Accepted.reader`

[`Accepted.reader`](lean/Cylor/Accepted.lean) passes only verified
endpoints to the reader, so `Reader.inspect` over it answers `invalid` for
a valid signature on an impossible index. The
[specification](../docs/cylor-xmss-history.md#reader-rules) and Python answer
`impossible`. Both reject, and no checkpoint differs. `packageReader`
keeps the endpoint and lets `Reader.inspect` apply the rule, so the native
reader answers `impossible`. `Accepted.reader` and its theorems are
unchanged.
