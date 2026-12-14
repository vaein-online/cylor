# When the pilot may restart a signing root

**Research only.** One supervisor may try `recover` on the original primary
after a crash **only** when it can establish [all four facts](#operator-checklist)
against a current independent record. Otherwise keep the root stopped.
If evidence is lost for good, retire it even if every signature verifies.

This is the plan for [the recovery experiment](WITNESS.md)
and [the document pilot](PILOT.md).
The [decision exercise](#repeat-the-decisions) needs no live infrastructure.
It models the operator's choice. The existing service accepts assertions
from its supervisor and has no independent journal.

## Workload and limits

Use disposable roots for a lab publishing synthetic batch manifests. One
serial publisher, one auditor and one reader who can miss a delivery share
a machine. Batches can wait for supervised recovery. A single local
PostgreSQL 17 primary and one serial `cylorService` per root keep the
[account checks](POSTGRES.md#separate-accounts) applicable and give the
operator one installation to fence. No replicas, automatic takeover or
second signing site.

**Requirements for one run.** Use 30 days of ten batches a day, one at a
time, at least an hour apart. Each batch signs one detached summary under
ASCII context `batch`, then publishes three manifests to revision 2
application `pilot` (hex `70696c6f74`). Use the zero-based sequence number
of each document across both uses, encoded as 32 big-endian bytes. Keep
the originals. The first batch alone exercises the application scenario.
Record any shorter or accelerated run as such.

- Provision principal 1 and archive readers 1 and 2. Reader 1 requires a
  full prefix from genesis. Reader 2 links 0, checks that `f` refuses the
  bridge to 2 over 1, then accepts that bridge without `f`. Link later
  records in order. At count 3 require equal commitments, prefixes 3 and
  1 and the second reader's gap [1, 2). Never upgrade coverage on restart.
- Plan for one lost publication reply after recording the commit and one
  primary process crash between requests. Budget 120 seconds wall time
  per request, ten minutes per uninterrupted batch and **15 minutes**
  from detection of a recoverable outage through both checkpoint checks
  and the next verified reply. Allow a day for emergency replacement.
  Missing a target fails the trial. A deadline never authorizes recovery.
- Use v3 `0x11` (decimal 17). The [capacity rule](DEFAULTS.md#size-the-root)
  gives 40 × 30 = 1,200 new bottom signatures, plus 300 for growth and
  lost bottom reservations, plus 1,024 for one parent burn without
  activation. A single 1,024-position slot is too small. Two levels of
  width 1,024 leave **1,046,052** spare after all 2,524 positions, and
  exercise certificate reuse and rollover. Count an installed last child
  even if its parent is full. Track the next usable ordinal across both
  uses, including skips. Exact committed retries spend nothing.
- Start [key replacement](SUCCESSION.md#when-to-start)
  three days before the scheduled end or at **1,174 remaining**,
  whichever comes first (3 × 40 × 1.25 + 1,024). Recalculate before
  increasing demand or allowing more interruptions. Stop on exhaustion,
  even during distribution. A successor starts new histories at zero.
- Set `--archive-bytes 33554432` on **every** start. With no conflicts,
  [each accepted record](POSTGRES.md#archive-budget) costs
  32 + 18,629 + 160 = 18,821 bytes. The two archives at 900 publications
  cost 16,938,900 and 16,920,175 bytes respectively, including 96 bytes
  for the gap. Preserve space for conflict evidence. An `archive-limit`
  reply saves neither an advance nor a conflict. End this trial and
  retire the disposable root. A larger limit needs a new trial with a
  new root and an explicitly enrolled budget.
- Allocate four CPU cores, 4 GiB RAM and 4 GiB free local storage to the
  service host including PostgreSQL. Budget 2 GiB peak service RSS within
  that RAM and 4 GiB separate storage for external evidence and backups.
  Pause if either disk falls below 1 GiB free. These are trial budgets.

**Prior measurements.** In the [recorded PostgreSQL runs](POSTGRES-BENCHMARK.md#recorded-runs)
on a Core Ultra 7 265K with warm files, serial `0x11` took median
[10.987 s to restart through a plain reply](POSTGRES-BENCHMARK.md#from-a-fresh-root-to-a-steady-signer)
with PostgreSQL up and 5.534 s at bottom rollover. The [publication median](POSTGRES-BENCHMARK.md#histories)
was 51.7 ms from [2,924 of 4,092 ordinary requests](POSTGRES-BENCHMARK.md#timing-coverage-across-both-batches).
Those elapsed times exclude runnable delay. [Reopening one 4,096-record archive](POSTGRES-BENCHMARK.md#resident-memory)
took service memory to 2,095 MiB. These runs predate archive admission
checks and used a different reader schedule. The
[packed reader comparison](POSTGRES-BENCHMARK.md#packed-archives) measures
one switch in each direction per process. The [first batch](PILOT.md#measured-against-the-deployment-plan)
measures two active archives with a journal. The full schedule remains untested.

Time every request including queueing, reader switches, journal writes
and pauses. Record maximum batch and restart wall times including fencing,
WAL replay, cold trees and reader authentication. Measure CPU, whole-host
memory pressure, service RSS, both archive charges, disk high-water
usage including retained WAL, backups, evidence and conflict growth.
If the limits fail, reduce the workload or resize and repeat before
claiming a fit. Missing measurements leave that requirement untested.

## Where the copies live

```text
Application trustee T                         Independent supervisor W
  offline full pins and cutovers  ------------> pin check before admission
  permanent retirement register  ------------> veto even after a restore
  publisher and readers' offline evidence     journal on separate storage
                                               DBA's isolated backup media
                                                          |
                                      one supervised request at a time
                                                          v
Linux service host S  +-----------------------------------------------+
                      | root supervisor       -> RUN/control          |
                      | local client worker   -> RUN/clients          |
                      |   owner + scoped reader tokens in memory      |
                      | cylor_service   DIR holds seed, key,          |
                      |                 service identity and mark     |
                      |        | peer as cylor_signer                 |
                      | PostgreSQL 17   PGDATA + WAL                  |
                      |   burns, certificates, publications, readers  |
                      +-----------------------------------------------+
```

- **S** follows [Setup](POSTGRES.md#setup) with `DIR=/var/lib/cylor/root1`,
  `RUN=/run/cylor` and a private local cluster. Use the documented
  [peer mapping](https://www.postgresql.org/docs/17/auth-peer.html),
  schema owner `cylor_owner`, DBA `postgres` and socket modes.
  `cylor_service` alone runs the signer. Keep its 0700 directory on
  local ext4. Never back it up, clone a running machine or resume a
  process image. Losing S can lose the seed, mark, database, WAL,
  credentials and local caches together. Rolling them back together is
  undetectable on S alone.
- The supervisor captures `create` output and control replies privately.
  Only a supervised `cylor_client` worker can use the client socket.
  Keep the tokens in supervisor memory. Pass them through private pipes
  for one authorized request, never through arguments, logs or backups.
  A reader operation needs the current owner token and its own reader
  token. The owner token also authorizes signing. Keep it from
  independent readers. PostgreSQL holds token digests. Discard the
  old owner token at recovery or handoff.
  Reader tokens survive owner rotation. Replace lost or exposed ones
  with `reader-token` before use, preserving the checkpoint.
- **W** is a second, independently administered machine. Its operator
  controls launch and admission on S over an authenticated management
  channel. S cannot rewrite W's log. The DBA keeps one physical base
  backup with streamed WAL on offline media separate from the journal,
  for restore drills only. It can roll back all database rows together.
  A restore never replaces the original primary for this pilot.
- **T** alone authorizes initial and replacement **full** keys. Enrol
  the trustee with publisher and readers in person. At a witnessed
  creation compare the full 265 bytes and root identifier with S and
  W. T records the application, revision, profile, old and new full
  pins, transition number and effective cutover in an offline register.
  Deliver and confirm identical entries in person at each reader.
  Reject missing, stale or conflicting authority. Neither an owner
  handoff nor a signer announcement authorizes a pin change.

| State | Loss allowed and retention |
|---|---|
| Seed, identity and mark | None for resumption. Keep only on S for the root's active life. Permanent directory loss ends that root. |
| Owner, burns, installed certificates, publications and both entire reader checkpoints | Zero committed changes may be lost, including unacknowledged writes. Keep all rows and reader evidence on S until retirement. If S is lost, W can identify a boundary but cannot reconstruct these rows. |
| Pending work, cached trees, tokens and replies | All may vanish. Discard continuations. A lost plain reply can cost the result and position. Recover a committed publication by exact retry only after reopening. |
| Original documents and delivered evidence | Publisher saves inputs before admission. Publisher and readers export exact signed bytes, skip entries, checkpoint summaries, gaps and conflicts to T's offline store before acknowledging receipt. Zero loss of acknowledged exports. Keep for 30 days after the run. They support offline checks only. |
| W's journal, backups and T's register | No missing journal events while eligible. Retain journal and drill backup until 30 days after the run. Loss of the drill backup costs the drill only. Preserve all full pins, cutovers and retirement decisions permanently outside S, even after cleanup. |

## How to establish the latest state

W supplies an independent record **before and after** each operation
while the root is eligible. [Retirement](#permanent-retirement) has its
own terminal record.
This requires a trusted admission path around the unmodified service.
No unattended clients, outstanding permits, bypass of the sockets or
unrecorded administrative writes are allowed. If that cannot be shown,
withhold `latest`. The [backend contract](BACKEND.md#handoff-and-recovery)
also requires truthful storage and exclusive execution.

1. Enrol one installation and an unused directory with W. Record the host,
   storage identity, PostgreSQL system identifier, timeline, database,
   socket, build and schema hashes and policy. Bind the new service ID,
   full key and root at creation. W serializes every client request,
   creation, reader provisioning, token change, handoff and recovery.
2. Before each dispatch after creation, compare a fresh snapshot and
   mark to the previous `END`. Append and durably flush `BEGIN` for every
   dispatch, including creation. Include the installation,
   sequence, previous entry digest and operation kind. Authorize exactly
   that request once. Wait for its definite service reply while withholding
   it from the application. A request can commit several times. The first
   burn can survive without a signature, publication or updated `DIR/mark`.
3. With the gate still held and all writes resolved, the DBA supplies one
   consistent read-only snapshot of the dedicated database. Check the
   changes against the operation and reply. Reject unexpected changes.
   Record principal, generation, version, matching signer mark and a SHA3-512
   digest of the **entire** logical state in a flushed `END` for that
   sequence. Only then release the reply or permit another operation.
   Do not record a successful end on `halted` or an uncertain outcome.
4. Cover every column of every [schema table](lean/postgres/schema.sql)
   in schema order, rows ordered by primary key, including empty tables.
   Include metadata, credentials as stored digests, owner and retirement,
   all branch counters and certificate bytes, exact applications, heads,
   packages and skips, reader pins, versions, records, adoptions, gaps and
   conflicts with both sides and bridges. Use unambiguous framing, e.g.
   length-prefixed table names, row counts and fields, distinct null tags,
   raw binary, canonical decimal integers and one-byte booleans. Keep
   private data out of the journal and trace.
5. On interruption reread W's authoritative durable tip directly in a
   fresh authenticated session. Check the binding, sequence and chain
   from enrolment. Only a complete `END` with no later `BEGIN` qualifies.
   A digest chain alone cannot detect truncation. Trust W to preserve its
   latest tip independently of S and refuse old sessions or restored logs.
   Never close an outstanding `BEGIN` from a post-crash snapshot. A crash
   between any commit and `END` may therefore cost the root. Losing a
   reply **after** `END` allows a restart if the other checks pass.

A lab harness may put W's files outside the directories it replaces and
simulate the admission channel. Record that shared physical failure domain.
The experiment must distinguish a missing final record from a confirmed
end, and a matching version from matching contents.

## Operator checklist

At first installation use the [separate accounts procedure](POSTGRES.md#setup).
For the drill add `local replication postgres peer` above the final reject
in `pg_hba.conf` before starting the cluster. This [physical replication
rule](https://www.postgresql.org/docs/17/auth-pg-hba-conf.html) admits
only the local DBA. Keep TCP disabled and allow two free WAL senders for
[pg_basebackup -X stream](https://www.postgresql.org/docs/17/app-pgbasebackup.html).
Take the backup as `postgres` over the local socket between requests
after the first batch. This extra login rule needs testing in the drill.

Record the reference commit, Lean 4.15.0, PostgreSQL 17 minor release,
binary hashes, actual storage and roles. Under W's gate use the documented
`create` arguments with profile 17, principal 1 and the archive limit above.
Creation goes live immediately. Withhold client access until T has enrolled
the full key and the supervisor has issued `reader 1 70696c6f74 archive`
and `reader 2 70696c6f74 archive`. Check both at genesis.

**On any doubt, close admission first.** Interrupt or drain pending work,
isolate clients, disable relaunch, resolve database sessions and discard
volatile permissions. Until cleared, no signing, finishing, publishing,
delivery, retries, authoritative reads, reader operations, continuity
claims, handoff or reset. Offline verification of held bytes under their
original pin remains possible.

1. Check T's current register and W's decision history before any launch.
   Honour any retirement, compromise or supersession permanently. A missing
   record is no clearance. Name a fresh attempt on W for this host, boot,
   root and storage. Collect live confirmations through the enrolled
   operators under continuous control. Never reuse a checklist.
2. Establish each [supervisor fact](POSTGRES.md#start-stop-and-recovery)
   below. A missing, expired or contradictory check means **STOP**.
   Repeat from step 1 after resolving it. Hold the fences through service
   and revoke admission immediately if any assurance changes.

| Fact | Who checks what for this attempt | When to withhold or invalidate it |
|---|---|---|
| `signer-fenced` | S's host administrator and W reconcile the sole host and seed inventory. Match the old process to its supervised launch and boot, disable all other starts, terminate it, wait for exit and check the service account has no worker left. Allow only the designated new launch. | Any surviving or unaccounted worker, clone, restart path or loss of host control. A [worker paused after its final check](RECOVERY.md#ownership-on-either-side-of-the-final-check) can still sign. A lease, new generation, directory lock or disconnected database cannot revoke its seed. Count any such entry against the old generation. |
| `primary-exclusive` | DBA and W enumerate all cluster starts and media, fence every old server and disable restart or promotion. Check old processes have exited or their hosts remain powered off and isolated. Match the sole running postmaster, mount, data directory and socket to the selected installation. Confirm WAL recovery finished and `pg_is_in_recovery()` is false. | Any unaccounted [old primary](https://www.postgresql.org/docs/17/warm-standby-failover.html), changed mount, server restart, other writer or lost isolation. A reachable primary cannot rule out another. |
| `identity-matches` | W and T compare the current register, installed binaries, schema, cluster identity, roles, paths and policy with enrolment. After fencing, start `serve` closed. Compare its full key and root with T and SQL, the service ID with enrolment and the current owner, generation, exact app, reader IDs, revision and retention with the last recorded state. Require the same archive limit. | A changed pin, process, configuration or unresolved handoff. Reconcile the durable owner with the witnessed transition. Never select a principal from a client's token. The service also checks the seed binding and compares its private identity to SQL during opening. |
| `latest` | DBA establishes uninterrupted original storage from W's mount, boot and maintenance history through completed WAL replay. W verifies the current closed journal tip and compares a new frozen whole-state snapshot, generation, version and signer mark with it. | Any new dispatch consumes the check. Any open, stale, inaccessible or broken record, storage discontinuity, unresolved transaction or difference in even one reader row blocks recovery. A [restored backup with a matching mark](RECOVERY.md#loss-of-the-authority) can still omit a burn. |

3. **RECOVER** permits one controlled attempt. With the same gate held,
   consume the checklist by recording the next `BEGIN` for
   `recover signer-fenced primary-exclusive identity-matches latest` on
   `RUN/control`. Require the [service checks](POSTGRES.md#setup), an
   `owner` reply for the stored principal with a new token, generation
   advanced once, SQL state version advanced once and a matching `END`.
   Check that the old owner is refused on a read. Reopen and compare
   **both** checkpoints with their expected versions, counts,
   commitments, next ordinals, prefixes, adoptions, gaps, retained
   counts and conflicts before releasing clients. A failed or uncertain
   step returns to STOP, including a lost recovery acknowledgement.
   Never repeat blindly.
4. After a lost delivery, read and retry the exact publication at the
   original index. If committed, require identical bytes and no new
   reservation. An uncommitted publication needs a fresh position.
   Never automatically repeat a plain signature. Check the next signature
   offline under the pinned key. Keep an uninterrupted trace of spent
   addresses in the experiment, including failed calls.
5. **RETIRE** if the original storage or signer directory is lost,
   the seed may have escaped, a retirement has begun or there is no way
   left to establish the latest complete state. For example, if W confirms
   a final `BEGIN` without any durable `END`, this pilot has no other
   independent source. An unavailable W while its tip may still be
   recovered means STOP. Finding a drill backup while the original is
   still available also means STOP on that candidate.

## Permanent retirement

Record the permanent veto at T under the full key and root. Mirror it at
W when reachable. Deny signing and reprovisioning even if S rolls back.
Keep everything isolated if recording fails. Once T confirms the veto,
fence old executions and follow the [retirement procedure](POSTGRES.md#retirement)
to remove seed access and mark SQL. Allow only supervised cleanup and
confirmation, including retries on reopening, never `recover`.

Log each cleanup result against the veto. This path neither requires nor
produces an `END`. Leave any open request unresolved. The service rewrites
the signer identity without the seed and can advance the SQL version
without advancing the signer mark. With no usable directory the DBA
retires the row when possible. An uncontrolled seed copy means compromise
even after retirement. Preserve old evidence without assuming trusted
origin or signing time. Only T can approve a fresh independent key.

## Evidence for this installation

**Demonstrated** refers to the linked reference checks or implementation.
**Assumed** identifies a dependency of this disposable experiment.
**Unmet** identifies evidence absent for this installation.

| Condition | Status and basis |
|---|---|
| Seed and token generation | Demonstrated in [service code](lean/postgres/CylorService.lean) that `/dev/urandom` reads require 64 seed bytes and 32 per token. Assumed by the host administrator that the kernel generator is initialized, healthy and independent at creation. Length checks cannot measure entropy. |
| Account separation and custody | Demonstrated for [peer logins, socket and directory permissions](POSTGRES.md#separate-accounts) in the test container. Assumed that S's root, DBA, schema owner, service and supervised client accounts, W and T are trusted within their roles. The DBA can replace state and root can read memory. Restrict privileged access, review launches and custody, disable dumps and swap and exclude secret material from traces. |
| Atomic changes and flushes | Demonstrated for [process interruptions and WAL recovery](RECOVERY.md#interrupted-signing-and-publication) and [file operations](LOCAL.md#what-the-store-must-guarantee). Require logged tables, `fsync`, `full_page_writes` and `synchronous_commit` on. Assumed that locks, atomic rename and flush acknowledgements on S and W hold. Power-cut durability is unmet without testing the selected filesystems, [controllers and drives](https://www.postgresql.org/docs/17/wal-reliability.html). Killing a process leaves hardware powered. |
| Independent evidence and exclusion | Demonstrated in the [container drill](WITNESS.md) for process exits, a paused signer, journal gaps, reader loss and physical database restores. Trusted supervision, current external storage and absence of hidden copies remain assumptions. All three roles shared one physical failure domain in the drill. |
| Leakage and physical faults | Unmet. Clear local sockets, process memory and old storage blocks need protection. No test establishes erasure, resistance to timing or other side channels, or fault resistance. Restrict physical access and isolate the lab. Stop on suspected corruption and treat possible seed disclosure as compromise. |
| Code and cryptography | Assumed correct compiler, runtime, native calls, hash answers and cryptographic hypotheses in [Assurance](ASSURANCE.md#what-a-deployment-would-still-have-to-establish). Process tests cannot supply those guarantees or authorize real keys. |

## Repeat the decisions

This model targets reference `b4ee226`.
From the checkout root with Python 3.10 or newer, run the decisions and
compare the plan to the [service sizing data](SIZING.md#size-the-postgresql-service).

```sh
make -C security deployment-check
python3 -B security/model/size_profiles.py --service --per-day 40 --days 30 --profile 0x11
```

The calculator recommends `0x11` for 1,200 signatures. Its alternative
all-publication example counts 1,200 packages. Use 900 for this mix.
The [exercise](model/test_deployment.py) checks the table below and
the sizing arithmetic. It uses symbols for compared database contents
and takes supervisor observations as inputs. Of 7,680 combinations of
root status, signer, primary, identity, lineage and journal status with
matching local state, only the fully confirmed one may attempt recovery.
It also checks missing and inconsistent state separately. No case with
unknown freshness permits signing.

Start each case with a crash **between** requests after the first batch.
Generation 0, version 16 is the expected boundary. Two reader creations,
a parent burn and activation, four bottom burns, three publications and
five reader advances account for all 16 changes. The next branch counters
are 1 and 4. Take W's last confirmed state, SQL and the signer mark to
agree unless specified. Change only the indicated evidence, then apply
the checklist before any replacement call.

| Observation | Decision |
|---|---|
| Original storage after WAL replay, all checks current | RECOVER |
| Missing signer-fenced | STOP |
| Missing primary-exclusive | STOP |
| Missing identity-matches | STOP |
| Missing latest because W is unavailable | STOP |
| Worker paused after the final ownership check | STOP |
| Old primary may restart | STOP |
| Full pin differs from the trustee's | STOP |
| Retirement register unavailable | STOP |
| Cached journal tip from a previous attempt | STOP |
| Restored backup, even with identical rows | STOP |
| Matching mark and version but reader gap missing | STOP |
| Matching mark and version but certificate changed | STOP |
| Matching mark on a backup missing a burn, final BEGIN confirmed open | RETIRE |
| Original primary intact but final BEGIN confirmed open | RETIRE |
| Only a backup survives, even though it matches W | RETIRE |
| Signer directory permanently lost | RETIRE |
| Independent record permanently lost | RETIRE |
| Seed copy outside custody | RETIRE |
| Reopen after retirement, local retirement flag rolled back | RETIRE |

A restore missing a burn can look identical on S to a clean stop at
version 16. W recorded a new request before a burn committed at
version 17. The signer died before updating its mark and
the only remaining database is a version 16 backup. W's unmatched
`BEGIN` cannot say whether that transaction committed. It rules out
claiming freshness in **both** cases. More time or faster storage
cannot change that decision.
