# What survived a PostgreSQL restore?

A restored client can ask for the same publication again. It gets the
stored package while its owner token is current. After an owner change
the old token is refused. The client cannot set either the allocator or
the reader checkpoint.

**A restored primary needs independent evidence.** In one run the
signer's record caught a backup three versions behind. In another, the
versions agreed and the backup still lacked a committed reservation.
With no evidence for `latest`, the supervisor withheld it and retired the
root. Neither restored primary served a regressed head.

The [supervised recovery drill](WITNESS.md) repeats the matching-mark
case with a durable request journal. It derives the four facts, recovers
on the original primary and exercises the trustee's permanent veto.

## Repeat the experiment

Use the [service dependencies](POSTGRES.md), including PostgreSQL 17's
`pg_basebackup` beside `pg_ctl`. Run as an ordinary user with a private
temporary directory on storage suitable for the experiment.

```sh
make -C security postgres           # existing contract and service checks
TMPDIR=/var/tmp make -C security postgres-recovery
```

The [driver](model/test_postgres_recovery.py) creates a temporary cluster
listening only on a private Unix socket. It uses a fresh disposable seed
per case and removes the test state. The two restores replace only that
cluster's stopped data directory with an online physical backup taken
with `pg_basebackup -c fast -X stream`. The signer directory survives
both. No existing service or database is required.

The traces below are from Linux, ext4, Lean 4.15.0 and PostgreSQL 17.12.
Each line summarizes one or more boundaries in the order observed.
The command prints the individual events. Positions start at zero,
and a branch shows the **next** position at each active level.

- Only [checkService](lean/postgres/CheckService.lean) has the test
  controls. It can hold the Nth occurrence of an event. The driver then
  kills the process, resumes it or injects an error. A dropped answer
  means the wrapper received PostgreSQL's real `COMMIT` reply and threw
  before returning to the service. No network failure was required.
- `commit` in the output pairs the calls just before and after a
  successful PostgreSQL commit. `reserved` and `activated` follow the
  signer mark write. `enter` follows the ownership check. `deliver` is
  the last point **before** a new package can leave. Only a socket reply
  counts as delivery.
- The test counts XMSS independently of replies. It observes the signing
  message hash immediately after generation of its randomizer, as in the
  [contract driver](lean/postgres/CheckPostgres.lean). It requires the
  expected tree and leaf at each call and rejects a repeated pair across
  all processes for the root, including calls during startup. These tests
  never interrupt signing between the two hashes. The contract suite
  separately covers failure on the randomizer itself.
- Python authenticates every new package from SQL, checks the previous
  commitment, ordinal and skip entry, then compares every stored row and
  the application head with its own history. A retry must match the
  original package byte for byte with no new commit or XMSS call. The
  same checks apply after recovery.

## Interrupted signing and publication

**Activation, profile 0x10.** Two levels of 512 positions. The first
kill lost a whole subtree. The second preserved the installed child.

```text
reserve 0 -> XMSS 0 -> return -> SIGKILL before activation commit
recover generation 1 -> next 1, no child
reserve 1 -> XMSS 1 -> return -> activate -> next 2 0 -> SIGKILL
recover generation 2 -> reserve 1/0 -> XMSS 1/0 -> return
commit k=0 ordinal=512 -> deliver -> next 2 1 -> exact retry
```

The released signature contained the exact certificate read before the
second kill. No parent signed again.

**Publication, profile 0x00.** One level of 512 positions, as in the
remaining cases. Each recovery below started the next owner generation
and refused the old token.

```text
reserve 0 -> answer dropped -> halted -> recover with next 1
reserve 1 -> XMSS 1 -> return -> primary crash before append commit
WAL recovery -> next 2, no row
reserve 2 -> XMSS 2 -> return -> commit k=0 -> answer dropped -> halted
recover -> exact retry k=0
reserve 3 -> XMSS 3 -> return -> commit k=1 -> SIGKILL before delivery
recover -> exact retry k=1
reserve 4 -> queue duplicate and conflicting requests for k=2
XMSS 4 -> return -> commit k=2 -> deliver -> exact duplicate -> conflict
next 5 -> exact retry k=0
```

The primary crash used `pg_ctl -m immediate`. The service stopped on the
broken connection. PostgreSQL recovered the reservation and discarded
the incomplete append. The two lost answers instead left durable writes.

## Ownership on either side of the final check

1. After reservation 0 the test administrator advanced the owner
   generation by SQL on the private primary. This injected replacement
   left the service connection healthy. On resuming, the old worker saw
   the change, halted and made zero XMSS calls.
2. Generation 2 reserved position 1. This time the worker paused **after**
   its last ownership read. A second process could not open the same
   directory. A test process with a copy could open its own directory,
   but PostgreSQL refused its attempt to recover while the session lock
   was held, even with all four facts asserted.
3. An immediate primary shutdown released that lock. The supervisor
   withheld `signer-fenced` from the copy. It stayed stopped. The driver
   killed the copy, removed it and killed the paused worker before
   authorizing recovery. Generation 3 signed at 2.
4. A real handoff committed while the supervisor was still awaiting its
   reply. A queued generation 3 request was refused. Principal 2 at
   generation 4 signed at 3. After handoff and recovery the token changed.
   The previous token failed even with the new principal and generation.

The last read cannot revoke a loaded seed. After that read the test
relies on the supervisor to prevent concurrent execution. Never resume
such a worker alongside a replacement. This is the [existing exclusion
assumption](BACKEND.md#handoff-and-recovery).

## Client rollback and reader recovery

The client saved its request for index 1 when its archive reader knew
only index 0. After publishing 1 and 2, the reader checked 2 with a
bridge over 1. Replaying the saved request returned the stored package.
Submitting 0 again gave `stale`. Neither changed the state version.

```text
reader version 1 -> count 1, verified prefix 1
reader version 2 -> count 3, verified prefix 1, gap [1,2)
commit k=3 -> deliver -> commit reader version 3 -> SIGKILL before acknowledgement
primary crash -> WAL recovery -> new generation -> saved request refused
reader version 3 -> count 4, verified prefix 1, gap [1,2)
retry k=1 under new owner -> exact package, next 4
```

The reopened checkpoint had the commitment and next ordinal computed
from record 3. Replaying that record was stale. Restart preserved the
gap and did not claim verification of the skipped signature.

### Interrupted archive load

On a fresh root the driver published and accepted 17 consecutive
records, then restarted the service. It held the second nonempty
`archive-batch` after PostgreSQL returned it. The first 16 records
had been decoded. `SIGKILL` left the client with no reply. The root
version and all 17 document and package pairs were unchanged.

After restart and recovery the client got the same checkpoint with
verified prefix 17. Replaying the oldest record returned `stale`.
Python verified a fresh signature at position 17.

The same check with two one-MiB documents crossed the byte boundary
after one record. The second fetch paused before decoding. Killing
the service again left no reply, no version change and identical
retained bytes. Recovery restored prefix 2, the oldest record was
stale and Python verified the signature at position 2. Only the test
executable has this pause point.

### Interrupted archive write

The archive first accepted a signed empty document. The next document
was one MiB containing all 256 byte values in order, repeated 4,096
times. The driver interrupted the same `receive` on either side of
`COMMIT`. Neither client got a reply.

| Interruption | Result after recovery |
|---|---|
| After writing and checking the row, before sending `COMMIT` | The root version stayed unchanged. Only the empty document and its original package remained. The old checkpoint matched exactly. |
| After PostgreSQL confirmed `COMMIT`, before the service acted on the answer | The driver also crashed the primary. WAL replay restored both document and package pairs byte for byte. The recovered checkpoint had verified prefix 2. Retrying the second record returned `stale`. |

Python verified a fresh signature at position 2. The serial and
parallel suites run this test as `test_large_archive_write`.

## Loss of the authority

| Physical backup | What the observer saw before loss | What stopped recovery |
|---|---|---|
| Generation 0, version 4, next 1 | Publication and reader both reached count 2. The signer marked version 7. | Both counts returned to 1 on disk. Even a deliberately false assertion of `latest` got `stopped` with reason `behind`. |
| Generation 0, version 0, next 0 | The reservation committed. A second connection saw next 1 before the signer died without marking it. | The backup and signer mark both said version 0. Only the observer knew about the missing burn. The supervisor could not assert `latest`. |

In both cases the service refused work while stopped. The supervisor
[retired the root](POSTGRES.md#retirement). The database carried the
retirement and the signer reopened retired. Even a recovery attempt with
all four facts could not restart it. There were no further XMSS calls.

**Loss of the entire trust domain** is outside this experiment. If the
signer, its mark and PostgreSQL all roll back together, nothing inside
can detect the restore or revoke a copied seed. Without an independent
record of the latest complete state and exclusive custody, keep the old
root out of service, retire it outside the restored domain and use a
fresh seed for any replacement. A signed head omits unpublished burns.

These are process and database observations. The tests use one account
and local test authentication. They do not establish physical power-loss
durability, replica freshness, remote fencing or secure erasure. Correct
storage flushes and truthful [supervisor facts](POSTGRES.md#start-stop-and-recovery)
remain operational assumptions.
