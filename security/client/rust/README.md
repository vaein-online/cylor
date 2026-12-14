# Cylor client for Rust

This synchronous Linux crate implements all eight operations of the
[v1 application interface](../../CLIENT.md).

**Research only.** Use synthetic documents and disposable keys. Keep each
root's signing authority on the existing service. The client assumes the
application has independently authenticated the full v3 public key.

Run `make -C security rust-client` from the checkout root for the
[standalone Cargo project](../rust-example/README.md), including its
path and pinned Git builds, the Python examples and lost reply checks.

## Use the crate

Use Rust 1.93 or newer. For adjacent checkouts, add this to the consuming
project's `Cargo.toml`.

```toml
[dependencies]
cylor-client = { path = "../cylor/security/client/rust" }
```

A Git dependency can select the same package by repository URL and full
`rev`. Build the native tools from that revision. Neither protocol negotiates
a version. The library uses `bnum` for fixed-width integers, `hex` for
byte conversion and `rustix` for nonblocking pipes, Unix sockets and
polling. The application needs no Python runtime or database driver.

```rust
use cylor_client::{Result, Verifier};
use std::time::Duration;

fn configure(key: &[u8]) -> Result<Verifier> {
    Verifier::new("./cylorRef", key, b"receipts", b"journal\0v2")?
        .with_timeout(Duration::from_secs(30))
}
```

The verifier owns its pins. Relative paths become absolute at construction.
Key layout checks do not authenticate a key. Configure the plain context
and history application locally. Keep each original document, publication
index and pins before writing.

`Service::new(verifier, run_dir, principal, generation, token)` takes the
verifier and the supervisor's connection details for the same root.
`service.verifier()` borrows it again. Construct a reader with
`Reader::new(number, token, ReaderMode::Compact)` or `ReaderMode::Archive`.
Pass the two distinct 32-byte credentials in memory. Keep tokens and encoded
requests out of arguments, logs and serialized objects.

## Verify offline

Build [the reference](../../REFERENCE.md#build-and-run) with
`(cd security/lean/crypto && lake build cylorRef)`. Pass the path to
`security/lean/crypto/.lake/build/bin/cylorRef` to `Verifier::new`.
Each call starts that executable once with `offline` and the pinned public
key. It needs no service, credentials, database or network. One deadline
covers writing the request, reading through EOF and waiting for exit.

```rust
use cylor_client::{Bridge, Endpoint, Record, Result, Verifier};

fn check(v: &Verifier, note: &[u8], signature: &[u8], first: Record<'_>,
         last: Record<'_>, bridge: Bridge<'_>) -> Result<(Vec<u32>, Endpoint)> {
    let address = v.verify(note, signature)?;
    let endpoint = v.inspect(last)?;
    v.compare(first, last, bridge)?;
    Ok((address, endpoint))
}
```

`verify` uses the plain context. `inspect` and `compare` use the history
application. There is no fallback. A successful comparison checks both
endpoints for consistency and **grants no audit coverage**. Supply the
intervening skip entries in increasing index order when bridging a gap.

Offline errors always have `may_have_changed == false`. Reject `Invalid`
and `Impossible` records. Preserve both records and the bridge on
`Conflict`. For `Inconclusive`, check each endpoint and the bridge.
`VerifierFailure` means the process failed, timed out or gave an unusable
reply. It establishes no verdict.

## Sign and publish

The supervisor must protect [`run_dir/clients`](../../POSTGRES.md#what-you-write)
and associate it and the credentials with the pinned key. The socket carries
no key. Each call sends one authenticated request,
reads one reply through EOF and closes the connection without retrying.

`service.plain(document)` returns the original detached signature bytes
after verification under the pinned context. `service.publish(index, document)`
checks the returned index and inspects the package under the pinned
application before returning the original package bytes. Both check the
document size before connecting. Each local check gets a fresh timeout.

Check **both** fields of an error. These are the signing outcomes observed
with the disposable service and scripted peers.

| Outcome | `may_have_changed` | What to do |
| --- | --- | --- |
| `InvalidArgument`, `Unavailable` | false | Nothing was sent. Check input sizes or the service path. |
| `Refused`, `ServiceError`, `Busy`, `Stopped`, `Retired`, `Exhausted` | false | No write. Check the request and supervisor status. Exhaustion prevents new signatures. Retirement is permanent. |
| Publication `Conflict` | false | The stored record is intact. Check the saved document and index. |
| `Uncertain` | true | A failed send, lost reply or inconsistent response, including the wrong index, leaves the write in doubt. Reconcile below. |
| `Halted` | true | Wait for supervisor recovery, then reconcile. |
| `Invalid`, `Impossible`, `VerifierFailure` | true | Reject the result. Check the pins, document and verifier before reconciling. A wrong key or missing executable can still leave a committed write. |

**Plain signing** has no lookup. Treat the position as spent after a
possible write. Signing again can spend another position.

**Publication** can be recovered. Read the same index and inspect the
stored package with the original document and trusted pins. Repeat a
publication only by explicit decision with the same key, application,
index and exact document. A committed match returns the same bytes.

## Read a stored record

```rust
use cylor_client::{Endpoint, Index, Record, Result, Service};

fn lookup(service: &Service, index: Index, document: &[u8]) -> Result<Option<Endpoint>> {
    let Some(row) = service.read(index)? else { return Ok(None) };
    let record = Record { document, package: &row.package };
    service.verifier().inspect(record).map(Some)
}
```

For `Service::read`, `Ok(None)` means no row at that index. A signing position
may still have been spent. `Ok(Some(row))` preserves the package and skip
bytes. The client checks the pinned layout, publication index, signing
ordinal and matching skip address. **Authenticate the package separately**
by inspecting it offline with the original document and the same pins.
The row contains no document and a read never invokes the verifier.

All read errors have `may_have_changed == false`. `Code::Unavailable` means
the request was never sent. `Code::Uncertain` means the exchange failed
after sending started or the reply was unusable. Neither establishes
absence. Service replies such as `Code::Refused` and `Code::Stopped`
remain distinct.

## Track reader coverage

`receive` inspects the document and package locally. A failed inspection
sends nothing. The service then checks the record against the provisioned
[reader](../../READER.md). For a full audit from genesis, require full
coverage on every delivery.

```rust
use cylor_client::{Reader, ReceiveOptions, Received, Record, Result, Service};

fn audit_next(service: &Service, reader: &Reader, record: Record<'_>) -> Result<Received> {
    let options = ReceiveOptions { adopt: false, require_full: true };
    service.receive(reader, record, None, options)
}
```

Only `Linked`, `Bridged` and `Adopted` advance the head. The default
options allow a bridge. For example, after accepting index 0, receiving
index 2 with `Some(&row1.skip)` leaves the gap `1..2` and a verified
prefix of 1 at count 3. With `require_full` that delivery returns
`Code::Incomplete`. To start a fresh reader at a positive index, set
`adopt` and pass `None` for the bridge. Even an empty bridge prevents
adoption. The verified prefix then stays zero.

`checkpoint` reports the service's coverage. Below `count`, exclude the
indexes before `adopted` and those in `gaps` to find the checked signatures.
Compact readers retain only the latest accepted record. Archives retain
every accepted record. A later delivery cannot fill a gap. For a new
full audit, replay from genesis in a separate reader.

**Reconcile before replaying.** Save the previous checkpoint. If a receive
error has `may_have_changed`, read the checkpoint again once the service
is available. Compare the version, head, coverage and conflicts. A lost
reply can hide an advance. A `Code::Conflict` stores evidence and increases
the version and conflict count even when the head and `complete()` stay
unchanged. A `Code::CheckpointLimit` returns no coverage. If memory permits,
raise the checkpoint budget and read again.

## Operation signatures

These are the v1 method contracts. All methods
borrow `&self`. Compatible v1 additions preserve the calls, returned fields,
limits and failure meanings. Breaking behavior requires a new client
interface version. The Cargo package version tracks implementation releases.

| Receiver | Method and return type | Meaning of success |
| --- | --- | --- |
| `Verifier` | `verify(document: &[u8], signature: &[u8]) -> Result<Vec<u32>>` | Root-to-leaf address digits |
| `Verifier` | `inspect(record: Record<'_>) -> Result<Endpoint>` | Authenticated index, commitments and ordinal |
| `Verifier` | `compare(left: Record<'_>, right: Record<'_>, bridge: Bridge<'_>) -> Result<()>` | Agreement only, with no audit coverage |
| `Service` | `plain(document: &[u8]) -> Result<Vec<u8>>` | Locally verified detached signature |
| `Service` | `publish(index: Index, document: &[u8]) -> Result<Vec<u8>>` | Committed and inspected package |
| `Service` | `read(index: Index) -> Result<Option<Row>>` | Absence or a structurally checked package and skip entry |
| `Service` | `receive(reader: &Reader, record: Record<'_>, bridge: Bridge<'_>, options: ReceiveOptions) -> Result<Received>` | Linked, bridged or adopted after local inspection |
| `Service` | `checkpoint(reader: &Reader) -> Result<Checkpoint>` | Reader state including half-open gaps, retained count and conflicts |

A `Record` borrows document and package bytes. Inspect a stored row with
the original document. For bridges, `None` means absent and `Some(&[])`
means present and empty. The default receive options disable adoption and
allow partial coverage. Check `Checkpoint::complete()` and `conflicts`
independently.

## Checks shared by the transports

- Use `Index` for a 384-bit publication index or signing ordinal and
  `Number` for 512-bit identifiers and checkpoint quantities. Widen an
  index with `Number::try_from(&index)` before counting past the last
  position. The largest profile has 2^384 positions. Use checked arithmetic
  on untrusted counts. Use `wire::index` and `wire::number` for canonical
  unsigned decimal input.
- Run `validate_document`, `Verifier::validate_signature` or
  `Verifier::validate_record` on every applicable input before I/O.
  `wire::bridge` validates its own bound. Bytes pass unchanged. Short
  signatures and packages go to Lean for a verdict. Use `Layout::address`
  and `Layout::ordinal` to check full replies.
- Use `wire::line` for a single request and `wire::reply` for the entire
  response. Check the field count and allowed verdicts for the operation.
  A malformed verifier reply means `Code::VerifierFailure`. A malformed
  socket reply means `Code::Uncertain`. An invalid local argument returns
  `Code::InvalidArgument` before sending anything.
- Each verifier invocation gets a timeout. A separate deadline spans
  connection, sending and receiving through EOF on the service socket.
  The default is 120 seconds and the maximum is 86,400 seconds. Socket
  replies include the final LF in the 4 MiB budget. Only checkpoint reads
  can override it with `Service::with_max_checkpoint_bytes`.
- Inspect both `error.code` and `error.may_have_changed`. Use
  `Error::new(code).after_write()` when a signing position, publication or
  reader state may have changed. A verifier failure after publication
  leaves the write in doubt. The same failure before receipt sends nothing.
  Never retry automatically. Follow the [v1 recovery rules](../../CLIENT.md#decide-what-to-do-after-an-error).

## Reproduce the checks

From the checkout root, install the [reference prerequisites](../../REFERENCE.md#build-and-run)
and cache the Cargo dependencies once. Then run the offline check.

```sh
cargo fetch --locked --manifest-path security/client/rust/Cargo.toml
make -C security rust-offline
```

The target builds only `cylorRef` from Lean. It tests process failures and
input limits and compares Rust with Python v1 on both published vectors.
Expect address `0/0/0` and seven history endpoints including both
commitments and the signing ordinal.

For signing and reader tests, install the [PostgreSQL 17 prerequisites](../../CLIENT.md#run-the-example)
and run these commands as an unprivileged Linux user after the
Cargo fetch above.

```sh
make -C security rust-signing
make -C security rust-readers
```

The [comparison harness](../../CLIENT.md#compare-a-separate-client) builds
both Lean programs and runs a [Rust test peer](examples/client_peer.rs). The peer uses `serde_json`
only for test input and output. The library has no JSON dependency.
On separate disposable roots the tests check these observations.

- Withholding each committed reply produced one request and `Uncertain`.
  The next signing position advanced from 0 to 1 for plain signing and
  to 2 for publication. Rust rejected a different document on inspection,
  authenticated the original and recovered the package byte for byte.
  The identical repeat and a conflicting publication left position 2 next.
- Empty documents and pins verified at ordinals 0 and 1. A 1,048,576-byte
  binary document with 4,096-byte pins verified at ordinals 2 and 3.
  Python v1 retrieved the same publication bytes at index 0 in each history.
- Refusal spent nothing. With a wrong key and then a missing verifier,
  each plain request and publication spent one position. Correcting the
  configuration let Rust inspect and recover both publications without
  spending another position.
- A database outage gave `Halted` and then `Stopped`. This outage left the
  next position at 0, but a halt can follow a reservation. After all 512
  positions were spent, new writes gave `Exhausted`. The identical repeat
  still recovered the package signed at ordinal 511.
- Paired readers matched on all checkpoint fields after a withheld
  receive reply. A bridge, a full replay and explicit adoption gave the
  same head at count 3 with verified prefixes 1, 3 and 0. A signed conflict
  increased the version and conflict count while preserving coverage.

For the ordinary suite, run in `security/client/rust` with Python 3.10+
for the profile and read comparisons. A scripted Unix peer checks Rust and
Python requests byte for byte and gives both clients the same synthetic
replies. Controlled peers also exercise contradictory receive verdicts,
the checkpoint invariants and the exact byte budget. The native comparisons
above are opt-in.

```sh
cargo test --locked
cargo test --locked --release
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
```
