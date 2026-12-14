# Run all eight v1 operations from Rust

**Research only.** Use synthetic documents and disposable roots. The
[example](src/main.rs) is a separate Cargo binary with one dependency,
[`cylor-client`](../rust/README.md). It uses no Python runtime or database
driver. The [test harness](../../model/test_client_example.py) provisions
the service, supplies credentials and checks the results against
[Python v1](../../CLIENT.md).

## From a clean checkout

Use an unprivileged account on x86-64 Linux. Install Git 2.29+, Rust and
Cargo 1.93+ with rustfmt and Clippy, the [Lean 4.15.0 reference
prerequisites](../../REFERENCE.md#build-and-run) and the
[PostgreSQL 17 prerequisites](../../CLIENT.md#run-the-example).
These include Make, a C11 compiler, pkg-config, OpenSSL 3 and libpq
development files, Python 3.10+ with SQLite, and the PostgreSQL server
and client programs. Set `CYLOR_PG_BIN` to their directory if needed.
The first run fetches locked Cargo dependencies.

```sh
make -C security rust-client
```

Look for the following output for both the path and pinned Git builds.
The service stops before a new process runs the offline checks.

```text
reader count 3, verified prefix 1, gaps [1..2], conflicts 0
Service stopped
offline address [0]
endpoint 2, comparison agree
```

The app signs a four-byte note with `plain`, uses `publish` for three
documents, then calls `read(1)` for the middle skip entry. The compact
reader uses `receive` at 0 and 2. The three checks answer different questions.

- **Authentication** comes from `verify` for the note and `inspect` for a
  document and its package. A stored row alone gives no such assurance.
- **Agreement** comes from `compare` with the middle skip. The endpoints
  agree even though the reader missed the signature at index 1.
- **Coverage** comes from `checkpoint`. The reader checked 0 and 2.
  In a separate paired-reader test, bridging, full replay and explicit
  adoption reach one head with verified prefixes 1, 3 and 0. Check
  conflicts separately from `complete()`.

## When a reply is lost

The harness also runs the same binary with three committed replies
withheld. Each call returns `Uncertain` with `may_have_changed` set.
There are no automatic retries.

| Lost reply | What the app can check | What the harness observes |
| --- | --- | --- |
| Plain signature | There is no lookup. Count it as spent. A new signature would be another spend. | Next position 1. Only the harness saw the signature. |
| Publication 0 | Read index 0 and inspect with the saved bytes and pins. Stop if unresolved. An absent row can still mean a spent position. | The recovered bytes match the withheld package. Next position 2. |
| First receive | Compare the fresh reader's saved checkpoint with a new one. Check the version, count, commitments, next ordinal, coverage, retention and conflicts before continuing. | One link, version 1 and complete coverage at count 1. No replay. |

The last two publications bring the total to four spent positions in
both runs. The interrupted run can still compare the history offline.
Two further runs also lose the recovery read or checkpoint. The app
stops with the original `Uncertain` and `may_have_changed = true`.
A failed read cannot rule out the earlier write.

Only repeat a publication by explicit decision with identical inputs.
A receive conflict can store evidence without moving the head. Follow
the [recovery table](../../CLIENT.md#decide-what-to-do-after-an-error)
for other failures, including a failed local check after a write.

## Add the client to your project

Build the [example manifest](Cargo.toml) independently with
`cargo build --locked --manifest-path security/client/rust-example/Cargo.toml`.
To use the same source in a new project beside a checkout named `cylor`,
copy [main.rs](src/main.rs) to `src/main.rs` and add this dependency.

```toml
[dependencies]
cylor-client = { path = "../cylor/security/client/rust" }
```

For a Git dependency, run this from a **public checkout containing this
example**. Pin its full commit and keep the generated lock file. Earlier
snapshots also used package version `0.1.0`. For example, public commit
`0d23500` predates `receive` and `checkpoint` and cannot build this app.

```sh
cargo new --bin ../receipts
cp security/client/rust-example/src/main.rs ../receipts/src/main.rs
cargo add --manifest-path ../receipts/Cargo.toml cylor-client \
  --git https://github.com/vaein-online/cylor.git --rev "$(git rev-parse HEAD)"
cargo build --locked --manifest-path ../receipts/Cargo.toml
```

Build both native programs with `make -C security client-build` at the
same revision. Neither protocol negotiates versions. The automated check
pins a local Git snapshot of the library inputs and prints its full ID.

The example expects a fresh private directory and a single writer.
Pass the absolute `cylorRef` path and independently authenticated full v3
public key in lowercase hex. For the online run append the protected
run directory, principal, generation and compact reader number. The
[supervisor](../../POSTGRES.md#setup) must bind these to the same root.
Supply the owner and reader tokens as two consecutive 32-byte values
on a private stdin pipe. Keep credentials out of arguments, files and
logs. Only the `clients` socket is used.

For offline checks in that directory, pass just the executable and
public key. The app keeps the note, exact document bytes, indexes,
plain context `example` and revision 2 application `journal\0v2` as
constants. It saves the returned artifacts under `saved/`. In your own
app persist the originals, indexes and all three trusted pins before
writing. A package cannot recover the original document.

## What the command checks

The target runs rustfmt, Clippy, rustdoc, debug and release tests,
the [Python suite](../../model/test_client.py) and the following Rust checks.
Python's `ValueError` maps to `InvalidArgument` or a type constraint.
Successful comparison returns `()` in Rust. Negative verdicts retain
[their v1 spelling and change flag](../rust/src/error.rs).

| Python v1 cases | Rust evidence |
| --- | --- |
| Both vectors | [Lean comparisons](../rust/tests/vectors.rs) check address `0/0/0`, seven endpoints, bridges, wrong pins, damaged inputs, conflict and impossible history. |
| Application and delivery | [External app](../../model/test_client_example.py) checks original bytes, signing positions and reader state. [Paired calls](../../model/test_client_peer.py) cover refusal, exact repeat, conflict, stale delivery, adoption, gaps, retirement, outage and exhaustion. |
| Boundaries | The paired calls include empty and maximum inputs and missing verifiers before and after writes. [Input](../rust/tests/inputs.rs), [offline](../rust/tests/offline.rs) and [socket](../rust/src/service/tests.rs) tests check rejection before I/O, deadlines and byte budgets. |
| Profiles and configuration | [All 256 profiles](../rust/tests/profiles.rs), paths, tokens, timeout limits, [384-bit indexes and 512-bit identifiers](../rust/tests/protocol.rs). Rust uses enums, unsigned integers and durations. |
| Service, reader and verifier replies | [Scripted reads](../rust/tests/read.rs), socket and offline tests, and [reader cases](../rust/src/service/tests/reader.rs) exercise malformed replies, contradictory verdicts, possible changes and exact checkpoint limits including LF. |
