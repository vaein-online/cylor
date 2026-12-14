# Can a matching backup restart this root?

**No.** A physical restore reproduced every byte of the last confirmed
logical state and matched the signer's mark at version 16. The original
primary had committed a reservation at version 17. The independent
supervisor saw an outstanding request and retired the root. Even a
complete backup failed the pilot's original-storage requirement.

**On the original primary**, after an interruption between requests,
all four checks passed. The next signature verified offline **12.937 s**
after the start of the outage. This is one observation in a disposable
lab, under the [pilot assumptions](DEPLOYMENT.md). Research only.

## Repeat the drill

Use the [PostgreSQL 17 dependencies](POSTGRES.md) for the first command.
For the second, use Linux, Lean 4.15.0 and the [rootless Podman
setup](POSTGRES.md#separate-accounts). It builds the service, runs without
network access and removes the container, including all test keys and
evidence. No existing database or keys are used.

```sh
make -C security postgres postgres-recovery
make -C security postgres-witness
make -C security postgres-accounts deployment-check
```

The [driver](model/postgres_drill.py) runs three fresh primaries. Each
starts with one accelerated [batch](DEPLOYMENT.md#workload-and-limits),
principal 1, profile `0x11`, application `pilot`, two archive readers and
a 33,554,432 byte limit on every start. Only the instrumented
[checkService](lean/postgres/CheckService.lean) has the pause points
and signing trace. The service protocol and stored formats are unchanged.

The drill ran at `91ffbc0`
on reference `bdb6a42`
with Linux x86-64, container overlayfs, Python 3.13.5, Lean 4.15.0 and
Debian PostgreSQL 17.12. The executable hashes use SHA3-512.

```text
checkService ab515ee9cd804cc0b8cbe23d7f8d430dd19b2ecd17b58fbad5d1e17771ffab38687b3f9f5ffe538de5f2a704d647bf8f35de2ec153c08e8286bf951b57038fb2
postgres     32ec4e7a2aead27e22f6dfa1a6d2b960e04e1f34d4521de57bee156b57a8d15197df74d656f04e3bd7271625c25f0ae6bb0a8d1e18082e582bb7217fced08395
```

## What survives a restore

W is the sole supervisor. T holds the full pin, root identifier and
retirement register. Their private files sit outside both the signer
directory and PGDATA. In this simulation container root acts for both
operators. The DBA runs PostgreSQL as `postgres`, `cylor_owner` owns the
schema, `cylor_service` runs the signer as database role `cylor_signer`
and `cylor_client` gets individual requests through pipes. The local
[physical replication rule](https://www.postgresql.org/docs/17/auth-pg-hba-conf.html)
`local replication postgres peer` let the DBA take a real online
[streamed backup](https://www.postgresql.org/docs/17/app-pgbasebackup.html)
with `pg_basebackup -c fast -X stream`. The drill stops the server,
isolates the old data directory and starts a copy of that backup at
the same path. It never copies the signer directory.

The [journal](model/postgres_witness.py) brackets every admitted operation,
including creation, controls that change eligible state and reads.

1. W compares the database and signer mark with the last confirmed
   `END`. It flushes a numbered `BEGIN` naming the operation before
   dispatch. One request can make multiple commits.
2. W holds the reply. The driver checks the signing trace, validates the
   reply and compares every expected row with the DBA's single read-only
   query. The Python model independently verifies signatures, packages,
   commitments and skips. Even a read must leave every row unchanged.
3. W flushes `END` with principal, generation, version, matching mark
   and SHA3-512 of the whole logical state before releasing the reply.
   The input is compact ASCII JSON in schema order, including all nine
   table names, empty arrays, every column name and rows in primary key
   order. Integers are exact, byte strings use PostgreSQL hex and nulls
   and booleans have distinct JSON types. This includes credential digests,
   certificates, reader pins, retained records, gaps and both sides of
   any conflict. The journal contains no tokens, seeds or record bodies.
4. Each event links to the previous digest, starting at installation.
   After flushing each event W replaces a separate trusted tip file and
   syncs the directory. It rereads the chain and tip for every attempt.
   A missing middle pair breaks the sequence. An old complete prefix
   fails against the current tip even when the omitted request was a
   read. An uncertain write fails the run. A disagreement between the
   files blocks admission. If the authoritative tip confirms a final
   `BEGIN` after fencing, no other independent commit record exists here.
   W leaves the request open permanently.

## Observed decisions

Each row is a fresh attempt. A plus means the supervisor established
that fact. A minus means missing, disputed or unchecked. W reads both
retirement records and checks the journal before launching a candidate.
If that fails, it stops before collecting any of the four facts.

- **S** requires the old signer to have exited and only the designated
  stopped process to be running under its account. The supervisor owns
  all starts and checks the process inventory in the container.
- **P** matches the sole postmaster to the launch record, data path and
  local socket. PostgreSQL must be out of recovery with no other client
  sessions or prepared transactions.
- **I** compares the stopped greeting, T's full pin, W's binding,
  signer ID, SQL identity, owner and generation from the last confirmed
  end, reader scopes, deployment settings, boot, cluster ID, timeline,
  roles, authentication files, binaries and live schema. Missing journal
  authority also withholds the owner check.
- **L** requires the original storage under continuous supervision and
  an exact match to the current closed end. The drill tracks device and
  directory inode through its own moves and starts. Replacing PGDATA
  preserved the cluster ID and timeline.

| Attempt | S | P | I | L | Decision and observation |
|---|:-:|:-:|:-:|:-:|---|
| Original after WAL replay | + | + | + | + | Recover once at closed END 20 |
| Withhold DBA launch record | + | − | + | + | Stop, exclusive launch unconfirmed |
| Change one byte of T's key | + | + | − | + | Stop, pin mismatch |
| Hide T's register | − | − | − | − | Stop, no retirement clearance |
| Hide all W's files | − | − | − | − | Stop, no independent record available |
| Hide W's tip | − | − | − | − | Stop pending access |
| Simulate interruption after END flush | − | − | − | − | Stop, tip still names BEGIN |
| Omit final checkpoint request | − | − | − | − | Stop, old complete prefix |
| Drop an interior pair | − | − | − | − | Stop, broken chain |
| Lose gap row only | + | + | + | − | Stop, digest differs at version 16 |
| Lose whole reader 2 advance | + | + | + | − | Stop, count back to 1 at version 16 |
| Restore intact version 16 | + | + | + | − | Stop, different storage |
| Pause generation 1 after its last check, restart primary | − | + | − | − | Stop, live worker and unresolved request, no replacement launched |
| Kill that worker | + | + | + | − | Retire, open BEGIN 32 despite a matching mark at 19 |
| Restore across unmarked burn | + | + | + | − | Retire, open BEGIN 21 and different storage |
| Reopen with T's veto | − | − | − | − | Retired before any launch checks |

Every refusal had **zero new replacement XMSS calls**. Stopped candidates
refused a direct test request. A paused worker precluded even a candidate.
The driver drains [actual signing events](RECOVERY.md#repeat-the-experiment)
through a delimiter, including startup, and rejects repeated physical
tree and leaf pairs across processes. The observer's trace and saved
expected rows check the experiment. They cannot supply a missing fact.

## Sanitized traces

```text
each root    parent 0 signed once, certificate installed
             bottom 0/0 plain, 0/1..0/3 publications 0..2, next 1,4
             reply 2 dropped after END, readers fetched rows independently
             reader 2 refused full coverage, then bridged over 1
END 20       generation 0 version 16, count 3, same head and next ordinal 4
             reader versions/retained 3,2 prefixes 3,1 gap [1,2)
             no adoptions or conflicts
```

**Process interruption.** The timer includes immediate primary shutdown,
signer SIGKILL and wait, WAL recovery, fencing, cold startup, the checks,
journal writes, retries and offline verification. One run met the
15-minute target. This short drill shared host resources and did not
provision the pilot's separate storage budgets. The [application pilot](PILOT.md#measured-against-the-deployment-plan)
records its own measurements with client v1.

```text
recover      generation 1 version 17, new token, old owner refused on read
             both checkpoints exact, all three packages and skips identical
             retries spent nothing, same certificate
plain        0/4 verified under original full pin, version 18, six XMSS total
BEGIN 32     0/5 reserved and marked at 19, held after ownership check
             primary restarted, worker still alive, no XMSS, kill, retire
```

**Physical restore.** A second database connection observed the burn.
W's outstanding request alone cannot distinguish a crash before the
commit from a crash just after it. Both must block resumption.

```text
backup       END 20, version and mark 16, next 1,4
BEGIN 21     publish 3, burn committed at 17, next 1,5, no XMSS or append
             kill before signer mark, no reply or END
restore      version and mark 16, next 1,4, every row matches END 20
retire       T veto under full key and root, W mirror, signer and SQL retired
restore      SQL flag gone, launch still denied, cleanup reopened retired
             direct request refused, SQL retirement confirmed again
```

**Simulated storage loss.** On a third root the DBA removed the reader
gap, then recreated the reader rows as they were before the bridge.
The driver checked that only the intended rows differed. These SQL
changes simulate damage. Neither the process kills nor the restores
test power loss.

**Existing assumptions.** The container shares one physical failure
domain. The operator still owes independent current W and T storage,
authenticated admission with no bypass, truthful flushes, exclusive
custody and an uninterrupted storage history. A joint rollback of the
journal and its trusted tip can hide truncation. An inode cannot prove
continuity against an in-place rollback. Without these controls the
pilot must withhold recovery. The drill supplies no production supervisor,
remote fencing, power-cut or secure erasure evidence.
