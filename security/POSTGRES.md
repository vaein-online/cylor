# The signing service on PostgreSQL 17

One process per root holds the seed and signs. One PostgreSQL 17 primary
holds what must never go back: the spent positions, the active
certificates, the published records and the reader checkpoints. This is
the [backend contract](BACKEND.md) made to run.

[Service benchmarks](POSTGRES-BENCHMARK.md) give signing and recovery
times, reader costs and database growth on a disposable primary.
Use the [sizing calculator](SIZING.md#size-the-postgresql-service) to
check a workload against separate service and database session limits.

```sh
make -C security postgres
```

That builds the service, starts a throwaway PostgreSQL cluster in a
temporary directory, runs the [contract suite](lean/BackendTests.lean) on
the service and then drives the service as a process. It needs the
PostgreSQL 17 server programs (on `PATH`, in `/usr/lib/postgresql/17/bin`
or in `CYLOR_PG_BIN`), the libpq headers and `pkg-config`, next to the
[native build dependencies](README.md#native-digests-and-v3-derivations).
That run uses one operating system account and a private socket with
`trust` authentication.

[CI](../.github/workflows/lean.yml) runs `make -C security postgres` on
pushes to `main` and pull requests. The Ubuntu 24.04 runner comes with
PostgreSQL 16. The job installs 17 from the [PostgreSQL project's Ubuntu
repository](https://www.postgresql.org/download/linux/ubuntu/) and leaves
cluster creation to the test harness. Missing server programs fail the job
even when the Lean build is cached.

Run the [separate accounts test](#separate-accounts) manually to check
the deployment with peer authentication.

By hand it looks like this. The three long values are shortened.

```text
$ cylorService create /var/lib/cylor/root1 /run/cylor "dbname=cylor user=cylor_signer" 0 1
key 00000003…          the public key to give to verifiers
root 9f3c…             the root identifier R
owner 1 0 5ce1…        principal 1, generation 0, and the token of that generation
listening

$ echo "1 0 5ce1… plain 01 02" | socat -t 120 - UNIX-CONNECT:/run/cylor/clients
signature 00…          one v3 signature of document 02 under context 01
```

## What you write

Three commands start the service. Bytes are lowercase hex, `-` for none.
Numbers are decimal.

| Command | What it does |
|---|---|
| `cylorService create DIR RUN CONNINFO PROFILE PRINCIPAL [--parallel] [--archive-bytes N]` | Makes the signer directory `DIR` with a fresh seed, creates the root in the database and serves it for `PRINCIPAL` at generation 0. `PROFILE` is the profile byte: `0` is one level of 512 positions, `16` is two. |
| `cylorService serve DIR RUN CONNINFO [--parallel] [--archive-bytes N]` | Opens an existing `DIR`. It starts stopped and signs nothing until `recover`. |
| `checkService …` | The same service with pause points and fault injection for process tests. Never for a real root. |

`RUN` is an existing directory. The service puts two sockets in it and
answers one request line with one reply line per connection.

**`RUN/clients`** takes `PRINCIPAL GENERATION TOKEN` and then a request.

| Request | Replies |
|---|---|
| `plain CONTEXT DOC` | `signature SIG`, `refused`, `exhausted` |
| `publish APP K DOC` | `package PKG`, `conflict`, `refused`, `exhausted` |
| `read APP K` | `row PKG SKIP`, `none` |
| `checkpoint READER READER-TOKEN APP compact\|archive` | `checkpoint VERSION COUNT COMMITMENT NEXT-ORDINAL VERIFIED-PREFIX ADOPTED GAPS RETAINED CONFLICTS`, `refused`, [`archive-limit`](#archive-budget) |
| `receive READER READER-TOKEN APP compact\|archive DOC PKG BRIDGE FLAGS` | a [reader verdict](HISTORY.md) such as `linked`, `bridged`, `conflict` or `invalid`, or `refused`, [`archive-limit`](#archive-budget) |

A reader request carries two tokens: the owner's, like every request, and
the reader's own. A reader token opens the one reader it was issued for,
under that reader's application and retention. Before reporting a
checkpoint, the service must have authenticated the accepted records
that the reader still keeps.

`BRIDGE` is `-` for none or `.` for an empty one. `FLAGS` is `-`, `a` to
adopt, `f` to require a full prefix, or `af`. Any request can also answer:

| Reply | Meaning |
|---|---|
| `refused` | Not the current owner, generation and token, or not this reader's token and pins. |
| `stopped` | The service waits for the supervisor. |
| `halted` | This request failed part way and the service stopped. A position that it reserved stays spent. |
| `retired` | The root is retired for good. |
| `error …` | The line was malformed or too long. Nothing happened. |

A document holds at most 1 MiB, an application name or a context 4096
bytes, and the bridge of one `receive` 786432 bytes. A longer one answers
`error …` before anything is reserved. These sizes keep one promise: every
record that `publish` accepted fits a `receive` line, at every profile. A
reader crosses a gap that needs a longer bridge in several steps.

**`RUN/control`** is for the supervisor: the service's own account or root.

| Command | Replies |
|---|---|
| `status` | `live PRINCIPAL GENERATION`, `stopped REASON`, `retired`, `retired REASON` |
| `recover signer-fenced primary-exclusive identity-matches latest` | `owner PRINCIPAL GENERATION TOKEN`, `stopped` when a fact is missing or a check fails, `refused` when the service is not stopped |
| `handoff PRINCIPAL GENERATION NEW-PRINCIPAL` | `owner NEW-PRINCIPAL GENERATION TOKEN`, `refused` when that is not the live owner, `stopped` when the database did not confirm it |
| `reader READER APP compact\|archive` | `reader READER-TOKEN`, `refused` when it exists, `stopped` |
| `reader-token READER APP compact\|archive` | `reader READER-TOKEN` with a new token, `refused` when there is no such reader, `stopped` |
| `stop` | `stopped` |
| `retire` | `retired`, `retired REASON` while the database does not carry the mark, `stopped` when the signer directory could not be rewritten |

A retired root answers `retired` to every command. A token is 32 random
bytes, shown once: the owner's in the `owner` reply, a reader's in the
`reader` reply. The supervisor passes the owner's to the clients of that
generation and a reader's to that reader. `reader-token` replaces a
reader's token: the earlier one opens nothing from then on.

The service gives a connection ten seconds for its request line and ten
for its reply, however the bytes arrive. Then it answers the next one.

## Building trees in parallel

**Serial builds are the default.** If the host has four available cores
and enough memory, `--parallel` can shorten startup, the first signature
on a deeper root and slot rollovers. Choose the mode each time you start
the process. This example creates a new `0x11` root for principal 1
using four-way builds.

```sh
cylorService create "$DIR" "$RUN" "$CONNINFO" 17 1 --parallel
```

On a later start, choose **one** of these commands. The first keeps
four-way builds and sets an [archive budget](#archive-budget). The
second returns to serial builds with the same budget.

```sh
cylorService serve "$DIR" "$RUN" "$CONNINFO" --parallel --archive-bytes 77090816
cylorService serve "$DIR" "$RUN" "$CONNINFO" --archive-bytes 77090816
```

The two options can appear in either order. You can also put
`--parallel` before `create` or `serve`. Use the same signer directory
and database and follow [normal recovery](#start-stop-and-recovery).
Switching in either direction changes no stored format, public key,
reserved position or installed certificate. It requires no migration.

The service builds the root slot during both creation and reload. It
uses the same builder for missing child slots, including after recovery
and at rollover. Three extra tasks help the request thread build one
tree at a time. The service waits for all three even on error. A failed
build spends no new position. The request thread alone handles ownership,
transactions and signing. The [Lean callback theorem](lean/postgres/ServiceIO.lean)
uses the [same digest and task assumptions](POSTGRES-BENCHMARK.md#what-was-compared)
as the benchmark. Recovery itself and requests served from cached trees
get no extra workers.

In the [paired height-10 measurements](POSTGRES-BENCHMARK.md#four-way-tree-builds-on-the-service)
on a busy host, the median `0x22` restart through reply fell from 39.57
to 17.64 seconds. Total service CPU for that restart rose from 22.32
to 25.44 seconds. Peak service memory across the signing runs rose
from 23.1 to 39.3 MiB. The [sizing calculator](SIZING.md#size-the-postgresql-service)
uses serial measurements. Measure on the intended host before budgeting
for parallel workers, especially for larger trees or several roots.

Run the service, recovery and recorded benchmark checks on Linux.

```sh
make -C security postgres postgres-recovery postgres-trees-recovery bench-postgres-check
```

[The tree tests](model/test_postgres_trees.py) observe CPU use by thread
in the ordinary executable during startup and child builds. They check
both switch directions on `0x10`, verify the signatures offline, compare
the installed certificates and follow the first rollover at ordinal 512.
They use `checkService` for interrupted builds and owner replacement.
Long timing runs remain opt-in with `make -C security bench-postgres-trees`.

## Archive budget

`--archive-bytes N` admits up to **N bytes per archive reader**, inclusive.
Use a nonnegative decimal integer. Zero admits only empty archives.
The default is 134217728 bytes (128 MiB), enough for all six
[measured archives](SIZING.md#database-and-history). Set the option
on **every start**. It belongs to the process, so omitting it on `serve`
restores the default. No database migration is needed.

| Retained item | Charge in bytes |
|---|---|
| One accepted record | Document length + package length + 64 for the commitment + 96 for the index and ordinal |
| One gap | 96 for its two endpoints, regardless of the number skipped |
| One conflict | Both signed records at the rate above, even if already held, plus the length of any stored bridge |

Lengths count binary bytes. Each index or ordinal costs the 48 bytes of
a history index. An ordinary successful bridge leaves a gap, without
retaining its proof. A conflict can consume space without moving the head.

After checking both tokens and the reader pins, the service measures
the stored rows in PostgreSQL before fetching their contents. The sum
and load share a read-only snapshot. The service caches one authenticated
checkpoint with its charge and drops it before loading a different reader.
For a new record or conflict it checks the additional charge before
writing. A request that exceeds the budget returns `archive-limit`.
The caller has no acceptance or saved conflict from that request.
Records, coverage and evidence stay intact and signing remains available.
An existing archive above a lowered limit gives this reply to both
`checkpoint` and `receive`. The service has checked only its size at
that point. Restart with enough space and follow
[normal recovery](#start-stop-and-recovery) to open it again. Reopening
still checks every retained record. Even a refused switch can leave the
previous reader needing a reload.

For each admitted archive, the same query reports the largest record
charge and the largest conflict charge. Each cursor fetches up to
16 rows with a target of 1 MiB of charged bytes. The service divides
1 MiB by that table's largest charge and rounds down, with a minimum
of one row. A larger row travels alone. Both signed documents, both
packages and any bridge of a conflict travel together. One outlier
can increase round trips for its whole table. Gaps still use 16 rows.

Hex strings and the libpq result need additional space. The service
decodes documents, packages and bridges directly into packed byte arrays.
The entire accepted history remains in memory. Verification still
decodes and authenticates every retained record before the first reply.
An interruption discards the partial load. Use the usual recovery
procedure and request the checkpoint again. These changes require no
database migration, token rotation or change to the wire format.

During an audit, `receive` decodes the document, package and optional
bridge straight into packed storage. It still authenticates the record
and checks the additional charge before writing. The service encodes
the SQL parameters from the packed bytes and compares the returned
record or conflict with the decision before committing. This change
also applies to compact readers. Publication and plain signing keep
their existing input paths.

### Sizing an archive

For `0x11` with 32-byte documents and 18,629-byte packages, each record
costs 18,821 bytes. For 4,096 consecutive records without conflicts,
`4096 × 18821 = 77090816`. To allow exactly that much on an existing root,
run the following with the service's usual directory and connection values.

```sh
cylorService serve "$DIR" "$RUN" "$CONNINFO" --archive-bytes 77090816
```

**Leave memory for reopening.** With these inputs the default admits
7,131 consecutive records. On the measured 4,096-record archive,
service RSS rose from 20 to 111 MiB during the audit, about 23 KiB
per record. Reopening in a fresh process peaked at 119 MiB for the
service and 115 MiB for its PostgreSQL backend. Median service CPU on
reopen was 43.2 seconds. Direct conversion during receipt leaves the
work of reopening unchanged.

Measure the actual workload on the intended host and leave room
for PostgreSQL and other processes. The
[paired benchmark](POSTGRES-BENCHMARK.md#auditing-large-documents) reports
separate service and backend measurements. The allocator may keep
pages resident after a switch back to compact.

Document size matters even at a low charge. On `0x01` just 17 one-MiB
documents cost 17,986,153 bytes under the budget. **Allow for the
audit too.** Receiving these documents peaked at 79.4 MiB in the
service, down from 137.4 MiB. The process still held 79.4 MiB after
the audit. Reopening in a fresh process peaked at 76.5 MiB. The
database backend peaked separately at 38.4 MiB during the audit and
34.2 MiB through reopening. The audit now peaks about 3 MiB above
reopen. Both paths authenticate one document at a time, with a
temporary byte list bounded by the existing one-MiB document limit.
This small difference gives little reason to replace the proved
verifier for this workload.
Do not apply a single RAM multiplier to the 128 MiB default.

The budget controls retained archive data. It does not cap process RSS,
incoming requests, verification work, allocator overhead, signing trees,
compact readers or database storage. A compact reader keeps one signed
record but can also keep gaps and conflict evidence. Compact readers
keep their existing policy so an archive limit cannot prevent them
from recording a conflict.

## What is kept where

| Where | What | Who may touch it |
|---|---|---|
| Signer directory `DIR`, mode 0700 | The seed, the public key, a random service identity, and in `DIR/mark` the highest owner generation and state version that the database acknowledged | Only the service's account. One process at a time: the directory is locked for the life of the process. |
| Database, schema `cylor` | Root row, branch, applications, publications, readers. The [schema](lean/postgres/schema.sql) says each field. | The role `cylor_signer` changes rows only as a transition needs. It cannot delete or rewrite a published record. |
| Supervisor | The current owner token and the reader tokens | Clients of the current generation, and each reader |

The seed is made inside `create`, never imported and never printed. The
database holds the digests of the tokens and no secret.

## Setup

The following example uses a dedicated PostgreSQL 17 cluster on Linux.
The database administrator runs the server as `postgres`. Turn off TCP
with `listen_addresses = ''`. Put its Unix socket in a directory owned by
`postgres` that other users can traverse but cannot write (0711). The
test uses `unix_socket_permissions = 0777` so that the server itself must
refuse unauthorised logins. Keep `fsync` and `full_page_writes` on.
The service asks for a flushed commit in every transaction itself.

Use these local rules in `pg_hba.conf`, in order, with no earlier
catch-all rule. The last line rejects other local logins to this cluster.

```text
local all   postgres      peer
local cylor cylor_owner   peer
local cylor cylor_signer  peer map=service
local all   all           reject
```

The corresponding `pg_ident.conf` line maps the operating system account
to the service's database role. Only that account matches.

```text
service cylor_service cylor_signer
```

Start the cluster with these files in effect. The operating system
accounts `cylor_owner` and `cylor_service` each have a private primary
group. The client account `cylor_client` belongs to the supplementary
group `cylor_clients`. Neither the service nor the schema owner needs
membership in that group. With `PGHOST` set to the socket directory,
run the following from the checkout as the supervisor (root here).

```sh
runuser -u postgres -- createuser cylor_owner
runuser -u postgres -- createuser cylor_signer
runuser -u postgres -- createdb -O cylor_owner cylor
runuser -u cylor_owner -- psql -Xw -d cylor -v ON_ERROR_STOP=1 \
    -v signer=cylor_signer -f security/lean/postgres/schema.sql

install -d -o cylor_service -g cylor_service -m 0700 /var/lib/cylor
install -d -o cylor_service -g cylor_clients -m 2710 /run/cylor
```

The set-group-ID bit on `RUN` gives **every new socket** the group
`cylor_clients`, including after a restart. Members can traverse the
directory and connect to `clients` (0660). They cannot replace either
socket or connect to `control` (0600). Recreate `RUN` with the same
ownership and mode after reboot.

Build with `cd security/lean/postgres && lake build` as a build user.
Install `.lake/build/bin/cylorService` on the service's path under the
operator's control. The supervisor starts it as `cylor_service`, keeping
standard output private because `create` prints the first owner token.
The [peer login](https://www.postgresql.org/docs/17/auth-peer.html) uses
no password.

```sh
runuser -u cylor_service -- cylorService create /var/lib/cylor/root1 /run/cylor \
    "host=$PGHOST dbname=cylor user=cylor_signer" 0 1
```

On subsequent starts use `serve` with the same directories and connection
string, without the profile and principal. Follow [recovery](#start-stop-and-recovery).

- Put `DIR` on a local file system that keeps
  [what the local store needs](LOCAL.md#what-the-store-must-guarantee):
  exclusive creation, a lock that holds for the life of the process,
  atomic replacement and a flush that reaches the disk. The service uses
  that store's file code for the seed and for `DIR/mark`.
- `create` never touches a `DIR` that exists. It says so and stops.
- When `create` fails after it made `DIR`, its last line says
  `create made DIR and then failed`. Only then remove `DIR` and run it
  again: that seed has signed nothing. Every other signer directory holds
  a seed and its record. Keep it.

Before an owner generation starts, the service checks what it can see:
the server is PostgreSQL 17 and a primary, `fsync`, `full_page_writes` and
`synchronous_commit` are on, the tables are logged, no other session works
on this root, the root row carries this directory's public key, profile
and identity, the public key comes from this seed, the branch decodes under
the profile, every active certificate verifies under the public key, every
application's count and head match its records, and neither the owner
generation nor the state version is behind `DIR/mark`. Storage that
really flushes is an assumption about the machine.

## How one request runs

The service loop is one thread. It finishes a request, reply included,
before it reads the next line. The decisions are the proved ones: the
[signer machine](SIGNER.md) picks the position, the
[publisher](PUBLISHER.md) admits and files a record, the
[reader rules](READER.md) judge a received record. The order of the
steps is the reference's too: the service runs the publisher's and the
reader's own programs. It adds the effects, each as one transaction:

1. Lock the root row. Stop unless generation and state version are the
   ones this session last saw.
2. Check the rows that the change touches, write exactly those, read them
   back, add one to the state version.
3. `COMMIT`. Only the answer `COMMIT` counts. Then write the new version
   to `DIR/mark`.

XMSS starts only after the reservation went through all three steps and
the owner generation was read once more. Any other outcome, a lost
connection or a failing hash provider included, stops the service where
it stands.

A reader's row counts the records, gaps and conflicts that the reader
keeps. The service opens a reader on the first request of an owner
generation and after a request for another reader. Once admitted under
the [archive budget](#archive-budget), opening reads every row, checks
those counts and authenticates the accepted records that the
reader still keeps. Replaying conflict pairs is a separate check because
those rows contribute no signatures to the verified prefix.

The reader's version and its skipped indexes must balance its count and
its conflicts, so a lost gap or a lost adoption mark shows. For an
archive reader the kept indexes also fix where each gap lies. If these
checks fail the service stops before reporting a checkpoint.

## Ownership transfer

`handoff 1 0 2` passes the root from principal 1 at generation 0 to
principal 2. Because the loop is one thread, the handoff runs between
requests: nothing is reserved, signing or waiting for delivery. One
transaction sets the principal, adds one to the generation and stores the
digest of a new token. From its commit on, the old token is refused.

The handoff commits on the database session of the owner that hands over,
and the root row must still be the one that this owner last acknowledged.
The service never connects again for a handoff. When that session is gone
or the answer to the commit is lost, the service stops. `recover`, with
its four facts, then reads the owner that the database holds and starts a
further generation for it. Every earlier token is dead either way.

A principal is a number. Which people or machines it stands for is the
supervisor's bookkeeping.

## Start, stop and recovery

A started service is stopped. So is one after `stop`, after a failed
request and after any doubt about a write. `recover` starts the next
generation of the stored owner, with a new token.

`recover` needs four facts that only the supervisor can know. Name each
one to assert it:

| Fact | What the supervisor has confirmed |
|---|---|
| `signer-fenced` | No other process, clone or restored machine can use this seed. |
| `primary-exclusive` | This server is the only primary. Any earlier primary is fenced. |
| `identity-matches` | This is the database of this root and of this deployment. |
| `latest` | The database holds the whole latest committed state. |

With a fact missing the service stays stopped. With all four it still
runs its own checks from [Setup](#setup).

The [disposable pilot checklist](DEPLOYMENT.md#operator-checklist) names
who supplies each fact and how the operator decides between recovery,
stopping and permanent retirement.

Stop the service with a signal at any time. A kill between a committed
reservation and the signature costs that position. It never brings one
back.

## What a restore can do

`make -C security postgres-recovery` exercises [crash recovery, stale
workers and physical restores](RECOVERY.md) with disposable roots. The
two backup cases show why a matching signer mark cannot establish
`latest` on its own. This target also needs `pg_basebackup`.

`make -C security postgres-witness` runs the [pilot recovery drill](WITNESS.md)
with separate accounts. The supervisor checks a journal outside the
restored directories before it can issue `recover`.

- **The same storage after a crash.** PostgreSQL replays its log.
  Continue only if the supervisor can establish all four facts. An
  unresolved request in the pilot journal can still prevent recovery.
- **A database older than the signer's record.** The service refuses it:
  the state version or the owner generation is behind `DIR/mark`. Every
  reservation, record and
  checkpoint that the service acted on was acknowledged and marked first,
  so a database of the same lineage that is not behind the mark contains
  all of them. Retire the root.
- **Signer directory and database rolled back together**, or a signer
  directory rebuilt from a copy. Nothing inside can see this. A machine
  snapshot is the usual way to get here. This is what `latest` and
  `signer-fenced` are for, and why copies and snapshots of the signer
  directory and of the running machine are forbidden.
- **A promoted replica.** It can lack the last commits and still claim to
  be a primary. `primary-exclusive` and `latest` are the supervisor's.
  This target configures one primary and no automatic takeover.

## When the database cannot be used

The request that meets the failure answers `halted` and the service stops.
From then on there is no reservation, signature, publication, read or
reader update. `recover` answers `stopped` and `status` gives the reason,
until the database is a usable primary again and the supervisor asserts
the four facts. Nothing is retried or answered from memory. Bytes that
were released before can still be verified offline with
[cylorRef](REFERENCE.md).

## Retirement

Retire the root when the latest state cannot be established.

```text
$ echo retire | socat - UNIX-CONNECT:/run/cylor/control
retired
```

1. From the command on, that process starts no owner generation again,
   whatever happens next.
2. The signer directory is rewritten without the seed. This needs no
   database and is the record that counts. If the write is not confirmed
   the answer is `stopped` and `status` says why. The directory then holds
   one of the two images. Start the service again: it says `retired` or
   `stopped`. Send `retire` again in the second case.
3. The root row is marked retired when the database can be reached, and
   the mark is read back. The guards then refuse every later change of
   any row of that root. While the row is not marked the answer is
   `retired REASON`. Send `retire` again until it is `retired` alone.
4. Every command answers `retired`, also after a restart and also when a
   restored database has lost the mark. The signer directory does not
   record whether the database was told, so a process that starts on a
   retired directory says `retired REASON` to `status`. Send `retire`
   once more: it marks the row again when the mark is missing.

**When the service cannot open `DIR`** (a damaged file, a lost mark),
nothing loads the seed from it, and no command can be sent. Retire by
hand:

```sh
rm -rf DIR        # after making sure that no service runs on it
psql -d cylor -c "UPDATE cylor.root SET retired = true, version = version + 1
                  WHERE root_id = '\\x9f3c…' AND NOT retired"   # as the schema owner
```

The seed was made in `DIR` and never left it, so no other directory can
sign for this root. The SQL statement can wait until the database is
back.

The service cannot reach other copies of the seed, and rewriting a file
does not erase what the disk held before. Destroy every backup of the
signer directory, and the medium when that matters. A new root always
gets a new seed from `create`.

## What the proof covers

The unit of the [contract](lean/Cylor/Backend.lean) is one root, its
whole publication archive and one provisioned reader. Pick any such
reader. [Protected.model](lean/Cylor/ServiceTransactions.lean) relates
the stored owner, branch, archive and checkpoint to the model at the
boundary of a request. During signing, the reservation and the held
result both refer to the branch **after** the burn. Only the interval
from XMSS entry to return has `calling` set. The token digests, the root
row's version and the mark are how the ports enforce this relation.

| Evidence | What it covers |
|---|---|
| Proved in Lean | [Signing transactions](lean/Cylor/ServiceSigning.lean) follow `Backend.step` at reservation, entry, return, activation, plain release, append and delivery. [request_path](lean/Cylor/ServiceReplay.lean) lifts one session's run of the executable publisher program to backend steps with the same branch, rows, replies and XMSS calls, including calls lost before release. The path excludes reader and supervisor commands. |
| Proved in Lean | [Reader and supervisor transactions](lean/Cylor/ServiceTransactions.lean) follow the same model for a pinned load, versioned save, handoff, recovery, interruption and retirement. The current owner alone can enter on a pending call. A stale actor or stopped authority cannot serve a request. Retirement is terminal. |
| Tested on PostgreSQL 17 | The SQL text, schema and guards, libpq binding, IO drivers, process and socket handling, token checks, signer-directory file writes, and actual XMSS calls are exercised by the [checks below](#what-the-checks-show). These implementations are outside the proof. |
| Assumed at the ports | The session reads current rows and a cached checkpoint at the same version is still that checkpoint. Each transaction leaves exactly the old or new state. Acknowledgement implies durability, including the mark. The service holds one gate, supplies the verifier's decisions and uses the reserved arguments for XMSS. Successful digests agree with the configured hashes. The supervisor establishes the [four recovery facts](#start-stop-and-recovery). |

The executable runs [these decisions](lean/Cylor/ServicePorts.lean),
[Signer.step and afterCommit](lean/Cylor/Signer.lean) and the
[publisher program](lean/Cylor/Publishing.lean). The proofs use the
database's actual outcome to describe the state on the next trusted
load. Only the acknowledgement reaches the continuation. A lost answer
stops the signer whether or not the change landed. A failure between
effects uses `interrupt`, including a failed read of a just-committed
package. A lost XMSS call can go directly from `enter` to `interrupt`.
A failed retirement write stops the process. On reopening, an image
without the seed establishes retirement before any recovery.

**When a generation is fenced.** The service closes that session.
The `fenced` theorem separates two views. The losing session gets no
continuation or package. Its stale request leaves the current authority
unchanged. Recovery takes the owner, branch, rows and checkpoint from
the trusted load. In the test that replaces generation 0 with 1 before
entry, recovery therefore starts generation 2.

**One request across an activation.** In `continue_job`, an acknowledged
parent `finish` installs the returned certificate and leaves the model
ready. The next burn is a `submit` by the same owner for the identical
job, at the parent's address followed by zero. The archive has not
changed, so the original admission still applies. These are two separate
transactions. An interruption between them keeps the installed child.
The service takes the gate once around the whole request. The signer
continues with the held document while the gate stays closed to other
requests. The driver pauses there and tries another submission and a
handoff directly. Both must answer `busy` before the driver resumes
the request.

Provisioning sets the starting state. Replacing a token, refusing a
credential, or changing a different reader leaves this projection
unchanged. A failure of such an operation can still interrupt the
service. The proof concerns the protected transitions at the ports.
It does not verify the IO interpreter or establish that a particular
restored primary is current.

Run the proof audit with `cd security/lean && lake build`. The audit
requires the service theorems and checks their transitive axioms.

## What the checks show

`make -C security postgres` runs two things on a real PostgreSQL 17
primary with disposable keys.

**The contract suite** ([driver](lean/postgres/CheckPostgres.lean)). The
ten scenarios of `BackendTests.suite` run on the service code, its
transactions and real XMSS calls.

| Real | Injected by the test | Written by the driver |
|---|---|---|
| Every transaction and its commit | Where a request waits: after a committed reservation, at the return of XMSS, after an activation and before delivery | The reports `reserved`, `invoked`, `activated` and `committed`, from the boundary where the held request stands |
| Every reply that ends a request, every refusal of a caller and every stop | An interrupt: the waiting request fails at its boundary | `withheld`, when the suite names the result that XMSS returned |
| The signer machine, key generation, XMSS and verification | A lost write: the server ends the session before `COMMIT`. A lost answer: `COMMIT` succeeds and the service is told nothing. | `refused`, when an idle owner sends `enter`, `returned`, `finish` or `deliver` with no request held |
| The trace of XMSS calls, read at the hash provider | Reader decisions, handed in at the storage boundary as the contract says | |

The third column exists because the contract names the steps inside one
request as events, and the service has no request for a step: a client
sends `plain` or `publish` and gets one reply. The process test below
sends those step names to the client socket and gets `error unknown
request` each time.

The trace check does not trust the service. An XMSS call counts when a
message hash follows the computation of its own randomizer. Each call
must be the one that the signer machine asked for, on a leaf that never
signed before, at an address that the database already showed as spent.
A copy of an old signer that makes one XMSS call must fail the suite.

What the suite expects is computed with the same SHA3-512 binding and the
same framing code as the service. The independent check is Python's: the
driver lists every signature and package that a request released, with
the key and the request, and [the model](model/cylor.py) verifies each
one with its own code and requires that no two share a position.

The same program then checks, outside the suite:

- An owner replaced while a request waits before XMSS makes no call.
- A hash failure inside XMSS, after entry: the entry is counted, nothing
  is released, the position stays spent and the next signature is at the
  next one.
- A branch of sixteen levels writes, reads back in order and rolls over.
  This one is storage only: its certificates have the right layout and no
  signature, and nothing signs.
- Real records pass the reference reader as linked and bridged, wrong ones
  are rejected, and the reader is rebuilt from its rows after a restart.
  A stored reader record that no longer verifies stops the service, for a
  checkpoint as for a new record. So does a reader that lost a gap row,
  and an archive reader that lost a gap row together with the count of
  it: no shorter checkpoint with a longer verified prefix is reported.
- A two-level root whose stored certificate is damaged in one byte, and
  still decodes with the right position and descriptor, starts no owner.
  No position is spent, and after the repair the next signature verifies.
- A hash provider that fails on an owner token stops the service, even
  when the request names a stale owner. A wrong token is only refused.
- A handoff after the service's database session was ended stops the
  service and leaves the owner in the database as it was. On a live
  session it commits, and the old owner is refused.
- A reader request without that reader's token is refused and changes
  nothing. So is one with the token of another reader, and one with a
  token that was replaced.
- The schema refuses forbidden writes from the signer role and from the
  schema owner. A read-only session, a second session on one root and an
  unlogged table are refused.
- A failed write of `DIR/mark` after a committed reservation stops the
  request without a signature. The position stays spent.
- A database moved back behind `DIR/mark` is refused, by its state
  version and, at the same state version, by its owner generation. Both
  restores are simulated: the row is moved back by SQL with the guards
  off.
- A retirement whose write in the signer directory fails answers
  `stopped`, and that process signs and starts nothing afterwards. After
  a completed retirement the database refuses a change of each kind of
  row of the root.

**The service as a process** ([test](model/test_postgres.py)). Python
talks to the sockets and verifies every signature and package with its
own implementation. It covers wrong owner tokens and wrong reader tokens,
a new reader token, a publisher retry and conflict, a document and a
context over their sizes, a handoff, unknown client requests, a zero
byte inside a line, a client that sends a byte now and then, a second
process on one signer directory, `create` on a directory that exists and
a `create` that fails half way, `SIGKILL` and recovery, a database
shutdown and return, a handoff after the database restarted under an idle
service, a failed write of `DIR/mark`, `SIGKILL` between a committed
reservation and XMSS, a failed retirement write followed by a restart,
retirement without a database, and retirement that survives a database
whose retired mark was cleared and marks that row again. That clearing is
simulated by SQL too. The test build injects both file write failures
before anything reaches the disk.

**Reader policy through the client socket.** `test_reader_policy` mixes
six readers on two applications under one disposable root. Each row below
runs in both compact and archive mode. The service decides every
`receive`. The driver checks every field of the checkpoint, including
the commitment and next ordinal derived from the signed record.

| Requests written by the driver | Real verdicts | Real checkpoint |
|---|---|---|
| Use a reader token under a different application, retention or reader | `refused` for both `receive` and `checkpoint` | Unchanged |
| Read indexes 0, 1 and 2 under `f` | `linked` each time | Count 3, verified prefix 3 |
| After index 0, send index 2 under `f` with the bridge Python derived from record 1 | `incomplete` | Count 1, prefix 1 |
| Send the same record and bridge without `f` | `bridged` | Count 3, gap [1, 2), prefix 1 |
| Start on the other application at index 1 under `af`, then `a` | `incomplete`, then `adopted` | The schema accepts adoption mark 1 at count 2, prefix 0 |
| Send index 2 under `a`, then `f`, then without flags | `adoption_error`, `incomplete`, then `linked` | Only the link advances to count 3. Mark 1 and prefix 0 stay. |

**Conflict at index 2.** The publisher first refuses a second document
for that index.

- **Injected by the test.** SQL disables two guards, removes the last
  publication from the first application, moves its count and head back
  one record and restores the guards. The allocator stays at position 6.
- **Real.** Publishing again signs at position 6. The original used 4.
  Each reader with all three signatures answers `conflict` and stores
  both records without a bridge. Version rises from 3 to 4 and conflicts
  from 0 to 1. The original head, count 3 and prefix 3 stay. The entire
  checkpoint is identical after a process restart.
- **Written by the driver.** Before and after restart, Python reads both
  documents and packages from `reader_conflict`, checks their indexes,
  ordinals and commitments and [replays the conflict](model/history.py)
  from those bytes.

The [test build](lean/postgres/CheckService.lean) then takes the same
conflicting record on the readers with a gap. Each `receive` answers
`halted`, and `checkpoint` answers `stopped` until recovery. The original
head, count 3, gap [1, 2) and verified prefix 1 survive all three failures.

| Injected by the test | Real result after recovery | Written by the driver |
|---|---|---|
| SHA3-512 fails when the service checks the incoming endpoint again to store the evidence. | Version 2, no conflict row | Python names the exact document hash input to fail on its second use. |
| Lost write by closing the connection just before `COMMIT` | Version 2, no conflict row | A request to arm the failure |
| Lost answer by closing the connection after a successful `COMMIT` and withholding its answer | Version 3, one conflict row | Python replays that pair from the database too. |

**Archive admission.** The contract suite watches a package at the
database connection. With the limit one byte short the package never
crosses it. At the exact limit the whole checkpoint comes back.
`test_archive_budget` runs the live service on a disposable root with a
2,069,444-byte budget, a one-MiB first document and two 320 KiB
documents in the conflict. It checks the following cases.

- An append one byte over budget leaves the root version and every reader
  row unchanged. The compact reader accepts the same record.
- A bridged record and a conflict fill the archive exactly. The next
  conflict cannot add evidence. Switching readers preserves the gap,
  verified prefix and evidence.
- After restart one byte below the stored charge, an authenticated open
  or receive gets `archive-limit`. A wrong token still gets `refused`.
  Python verifies a fresh signature after both the append and open refusals.
- Restoring the budget restores access to the same checkpoint and the
  stored conflict replays. Finally the test changes the oldest document
  in SQL without changing its length. Reopening stops the authority.

The storage checks inject 17 distinct conflict rows, with absent, empty
and nonempty bridges. They check fetches of 16 and one, then add
conflicts costing 256 KiB and 256 KiB plus one byte. The batch size
changes to four and then three. A final conflict with a one-MiB bridge
forces 20 single-row fetches.
They compare the entire archive and its charge across fetches and
check the evidence again after recovery and a switch. The
[interrupted loads](RECOVERY.md#interrupted-archive-load) cover both
row and byte boundaries. A [large write](RECOVERY.md#interrupted-archive-write)
is interrupted before and after commit. Recovery returns the expected
checkpoint and retained bytes, and Python verifies the next signature.

Run the focused process tests after building the service and
`checkService`. The long [audit comparison](POSTGRES-BENCHMARK.md#auditing-large-documents)
remains opt-in.

```sh
(cd security/model && python3 -B -m unittest -v \
  test_postgres.PostgresBackend.test_archive_budget \
  test_postgres.PostgresBackend.test_reader_policy \
  test_postgres_recovery.Recovery.test_archive_load \
  test_postgres_recovery.Recovery.test_large_archive_load \
  test_postgres_recovery.Recovery.test_large_archive_write)
```

**Time.** With the binaries already built, `make -C security postgres`
took 183.96 s before these checks (`b604c80`)
and 203.45 s with them on a Core Ultra 7 265K, PostgreSQL 17.12 and
Lean 4.15.0. That 19.49 s difference includes variation in the other
tests. The driver timed `test_reader_policy` itself at 12.85 s, from
creating the root to checking the last recovered checkpoint.

**CI time.** On 13 December 2026 the timing workflow (`1f7e22d`)
ran three jobs on `ubuntu-24.04` with PostgreSQL 17.12, then repeated
each with its saved Lean build. These are whole job times in minutes and
seconds, including setup and cleanup, before `test_reader_policy` was added.

| Lean build | Job 1 | Job 2 | Job 3 |
|---|---:|---:|---:|
| Clean | 6:54 | 9:17 | 7:28 |
| Cached | 5:54 | 7:12 | 6:02 |

The job has its own 15-minute limit. That leaves 5 minutes 43 seconds
beyond the slowest clean run for slower runners and the added reader tests.

`make -C security backend` stays the simulation. Its output says so.

## Separate accounts

```sh
make -C security postgres-accounts
```

Run this manually on Linux with rootless Podman that supports
`--build-context` and the project's pinned Lean toolchain. The
[script](test-postgres-accounts) copies the toolchain into a separate
build stage. The [image](lean/postgres/Containerfile) gets
PostgreSQL 17 and the native dependencies from Debian trixie. The first
build needs network access. The test container runs with networking off
and no host directories mounted by the script. The accounts, primary and
signing keys live inside it. Podman removes the container on exit and
caches the build. This target stays out of CI.

[The test](model/postgres_accounts.py) loads the schema as
`cylor_owner` and runs the process test with the rules in [Setup](#setup).
Container root starts and stops the service as `cylor_service` and acts
as supervisor on `control`. The client process runs as `cylor_client`.
It sends signing, publication, read and reader requests through `clients`,
including after the service recreates the sockets. The test checks the
socket owners, groups and modes and requires permission errors on real
connections and directory access.

| Account | What the run checks |
|---|---|
| `cylor_client` | Can use `clients`. Cannot open `control`, enter the signer directory or log into the database. |
| `outsider` | Outside the clients group. Cannot use either socket, enter the signer directory or log into the database. |
| `cylor_owner` | Owns the schema. Cannot use either socket, enter the signer directory or log in as `cylor_signer`. |
| `cylor_service` | Logs in as `cylor_signer`. Cannot log in as the owner or administrator, create a table in the schema, disable the publication guard, or update, delete or truncate publications. |

The contract driver opens both the signer connection and the administrator
connection in one process. It needs to end sessions and change guarded
rows to simulate faults. It therefore runs as `postgres` on the same
cluster with `role=cylor_signer` on its signer connections. This tests
the effective role's grants. The process and permissions tests exercise
the actual peer login. No extra login rule is needed for the driver.

The [trust model](BACKEND.md#who-can-sign) still includes root, the
database administrator, the schema owner and the service account. Root
can change identities, the administrator can assume a database role and
the owner can disable guards. The run assumes the operator protects those
accounts, the service binary, the seed and the supervisor's token delivery.

## Limits

- **The supervisor's four facts are not verified.** No program inside one
  trust domain can prove that no copy of that domain runs elsewhere.
- **`DIR/mark` is no independent witness.** It lives with the seed, so it
  catches a rollback of the database alone.
- **A state version at or above the mark does not prove the latest
  state.** It orders states of one storage lineage. Whether this is that
  lineage, whole, is the supervisor's fact `latest`.
- **The seed is a file.** The [trust model](BACKEND.md#who-can-sign)
  already places the signer account, its storage, memory and backups
  under the operator's control.
- **Tokens and documents cross a local socket in clear.** File permissions
  are the access control, since every client is on the service's machine.
- **One request at a time.** Reading the request and writing the reply
  each have a ten-second deadline. Processing between them can take
  longer. A rollover or an [archive reopen](POSTGRES-BENCHMARK.md#auditing-large-documents)
  can delay every other request on the same root for tens of seconds.
- **The guards in the schema are a second line.** The schema owner can
  switch them off. The database administrator is inside the trust model.
- **The service rechecks retained records when it opens the reader.**
  Later requests trust the verified copy in memory and check the reader's
  own row. If the schema owner removes an accepted record in between,
  the service detects the missing row the next time it opens that reader.
- **An archive reader lives in memory whole.** Opening it authenticates
  every kept record, and each accepted record costs the database and the
  hash provider the same at every length. The reader's program also
  walks the kept list once per accepted record. That walk hashes nothing.
  Budget for the [audit and reopen peaks](POSTGRES-BENCHMARK.md#auditing-large-documents)
  as well as the database space for the records.
- **Where a compact reader's gaps lie is taken as stored.** It keeps one
  record, so its rows show how many indexes it skipped and not which
  ones. A gap that is lost is found. A gap that is moved to other indexes
  of the same width is not.
- **Two roots whose identifiers start with the same four bytes** share a
  session lock and cannot run at once on one database.
- **A root does not move to another signer directory.** That would need a
  second copy of the seed.
- **No request log.** The database already holds every position that was
  spent and every record that was published. A log of requests would keep
  documents and add nothing that a recovery reads.
- **Not every profile runs to exhaustion.** The larger ones hold more
  positions than any test can spend. The [proofs](SIGNER.md) cover every
  profile, and the checks here run two profiles and one deep branch.
