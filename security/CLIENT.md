# Python application client v1

Use [`cylor_v1.py`](client/cylor_v1.py) with **one trusted v3 public key**
and **history revision 2**. This is a research interface. Use disposable
roots and synthetic documents. The [assurance conclusions](ASSURANCE.md)
still apply.

The [standalone Rust example](client/rust-example/README.md) runs these
eight operations and demonstrates recovery with replies withheld.
Run both clients together with `make -C security rust-client`.

## Run the example

From a clean checkout as an unprivileged Linux user, run

```sh
make -C security client
```

Install the [reference build dependencies](REFERENCE.md#build-and-run)
including Lean 4.15.0 and OpenSSL 3, plus [PostgreSQL 17](POSTGRES.md)
server and client programs and libpq development files. Set
`CYLOR_PG_BIN` to the directory containing `postgres`, `initdb`, `pg_ctl`
and `psql` if needed. The Python module uses only the Python 3.10+
standard library. The tests also use its SQLite support.

The command builds `cylorService` and `cylorRef` from this checkout.
The [test harness](model/test_client.py) starts a private primary, creates
a fresh root and provisions readers. It passes credentials in memory to
the [example](client/example.py), shuts down the signer and runs the
offline part. It also exercises lost replies and runs the same offline
functions on the two published vectors, each with its own key.
Expect these lines among the test results.

```text
reader count 3, verified prefix 1, gaps ((1, 2),)
offline address (0,)
endpoint 2, comparison agree
```

The reader checked signatures 0 and 2. The skip entry for 1 connected
the endpoints while leaving the half-open gap [1, 2). A second reader
checks all three signatures and reaches the same commitment.

## Compare a separate client

With the same Linux prerequisites, run both comparisons from the checkout.

```sh
make -C security client-peer
```

The [harness](model/test_client_peer.py) runs a separate
[Python v1 program](model/client_peer.py) by default. To test another
implementation, set `CYLOR_TEST_PEER` to the absolute path of its compiled
test program. Each case uses a fresh root and can run on its own.

```sh
make -C security client-peer PEER_TEST=test_client_peer.Comparison.test_signing
make -C security client-peer PEER_TEST=test_client_peer.Comparison.test_readers
```

- **Signing** withholds a detached signature and a publication after the
  service replies. Each spends one position. Python reads the committed
  row. The peer reads and inspects it, explicitly repeats the same publication
  and tries different bytes at that index. Both attempts leave the next
  position at 2. Never repeat the detached signature request. The additional
  signing cases check empty and maximum inputs, refusal, a wrong public
  key, a missing verifier, a database outage and recovery after exhaustion.
  Run these cases with the Rust peer using
  [`make -C security rust-signing`](client/rust/README.md#reproduce-the-checks).
- **Reader comparison** uses Python to publish the empty and binary documents once.
  Both clients read the same packages and skips but advance separate
  readers. The harness checks a lost receive by checkpoint, then tries
  the gap with no bridge, an empty bridge and the middle skip. The compact
  and archive heads agree at count 3 with verified prefixes 1 and 3.
  A third pair explicitly adopts index 1 and reaches the same head with
  prefix 0. The harness uses the backend test fixture to sign an alternative
  at index 2 on the disposable root using a fresh position. Both the compact
  and fully audited archive readers record the conflict without moving the
  head or changing coverage. Run `make -C security rust-readers` for the
  [Rust comparison](client/rust/README.md#reproduce-the-checks).

### Test program interface

Run only trusted test programs. They run as the same Linux user as the
harness. The harness owns PostgreSQL, setup and control. For each call
it starts the program without arguments in a fresh private directory.
It sends a single JSON object on stdin and reads a single JSON object
from stdout through EOF. Keep credentials in memory and never log the
input. The harness suppresses program stderr and omits raw output from
failure reports.

The input includes `op`, `executable` (absolute path to `cylorRef`),
`key`, `context`, `app`, `run_dir`, `principal`, `generation` and `token`.
Use the socket at `run_dir/clients`. The harness forwards one request
to the service, drains the real reply and optionally gives the program
EOF instead. A second connection fails the test before forwarding.
The program gets no advance notice of a lost reply.

Encode bytes as lowercase hex strings, including `""` for empty bytes.
Use JSON numbers for the small integers in these tests. A `reader` object
contains `number`, `mode` and `token`. Return `{"ok": value}` on success
or the two fields `code` and `may_have_changed` on a v1 error.

| `op` | Additional input fields | Success value |
|---|---|---|
| `plain` | `document` | Signature |
| `publish` | `index`, `document` | Package |
| `read` | `index`, optionally `document` | Object with `package` and `skip`, or `null`. When given a document, the test program also calls `inspect` on a present row before returning it. |
| `receive` | `reader`, `document`, `package`, `bridge` (`null` when absent), boolean `adopt` and `require_full` | Verdict string |
| `checkpoint` | `reader` | All nine [checkpoint fields](#calls) plus boolean `complete`. Use arrays of pairs for gaps and `null` for absent adoption. |

## Select the interface and the root

Put `security/client` on the Python import path or copy the single module.
Import `cylor_v1` explicitly. Compatible v1 additions preserve the calls,
return fields and failure meanings below. Breaking changes require a
new module name. Use the two native executables built from the same
revision as the client. Neither [socket](POSTGRES.md#what-you-write) nor
[offline protocol](REFERENCE.md#line-protocol) negotiates a version.
There is no legacy or plain verification fallback.

```python
from pathlib import Path
import cylor_v1 as cylor

def connect(trusted_key, run_dir, principal, generation, owner_token,
            reader_number, reader_token):
    v = cylor.Verifier(
        executable=Path("security/lean/crypto/.lake/build/bin/cylorRef").resolve(),
        key=trusted_key, context=b"example", app=b"journal\x00v2", timeout=120)
    service = cylor.Service(verifier=v, run_dir=Path(run_dir), principal=principal,
                            generation=generation, token=owner_token)
    reader = cylor.Reader(reader_number, reader_token, "compact")
    return v, service, reader
```

Pass paths as nonempty strings or `Path` objects. Relative paths become
absolute at construction. The executable must remain available when
verification runs.

Supply the **full key bytes** from an independently authenticated source.
The first four bytes must encode 3 in big-endian order. Byte 4 selects
the [profile and lengths](../docs/cylor-xmss-spec.md#7-capacity-cost-and-the-2048-example).
Choose the expected plain context and history application identifier
locally. Keep all three pins with the application. Use a separate
verifier and history for a [successor root](SUCCESSION.md).

The supervisor must bind the protected `run_dir/clients` socket, current
principal, generation, owner token and reader credentials to that root.
This is the [existing service trust model](POSTGRES.md#setup). The
socket carries no public key. A misdirected write can spend a position
before the client checks the reply. A checkpoint and a stored row rely on
the trusted service. Authenticate a retrieved package with the original
document before relying on it. Keep tokens in private memory, out of
command lines, logs and serialized objects. The client omits them from
object representations and reports errors by code. It never opens
`control` or connects to PostgreSQL.

## Calls

All calls are synchronous. Keep the original document bytes, each
publication index and the corresponding pins in application storage.
Save them before sending a write. Preserve both records and any bridge
needed to replay a comparison.

| Call | Successful return and effect |
|---|---|
| `service.plain(document)` | Detached signature bytes checked with `v.verify`. Spends a position. |
| `service.publish(index, document)` | Committed package bytes checked with `v.inspect`. A new publication spends a position. An exact retry returns the stored bytes. |
| `service.read(index)` | `Row(package, skip)` or `None`. Checks layout, index and address. The row contains no original document. |
| `service.receive(reader, record, bridge=None, *, adopt=False, require_full=False)` | Checks the endpoint locally, then advances the service reader on `"linked"`, `"bridged"` or `"adopted"`. Request a full prefix explicitly to disallow partial coverage. |
| `service.checkpoint(reader)` | `Checkpoint(version, count, commitment, next_ordinal, verified_prefix, adopted, gaps, retained, conflicts)`. The last two fields are counts. |
| `v.verify(document, signature)` | Tuple of address digits in root-to-leaf order. |
| `v.inspect(record)` | `Endpoint(index, before, after, ordinal)` with the commitments on either side of the authenticated record. |
| `v.compare(left, right, bridge=None)` | `"agree"` for consistent committed prefixes. Both endpoints are checked. |

Construct each record as `cylor.Record(document, package)`. The last
three calls use only `cylorRef offline` and the pins. They require no
reader, credentials, server or database. **Agreement gives no audit
coverage.** Only a reader tracks coverage. Its `complete` property means
`verified_prefix == count`. Check `conflicts` separately. The adoption
index is `None` when absent. Gaps are ordered pairs of indexes with
exclusive ends. Both `"compact"` and `"archive"` readers follow the
[reader policy](READER.md).

## Encoding, limits and deadlines

Use Python `bytes` without text conversion or normalization. Wire bytes
are lowercase hex with `-` for empty. A bridge is the concatenation of
intervening skip entries in increasing index order. `None` means absent
(`-`) and `b""` means present and empty (`.`). Integers use unsigned decimal
on the interfaces. One request and one reply each end in a single LF.

| Input | Inclusive v1 limit |
|---|---|
| Document, including each side of a comparison | 1,048,576 bytes |
| Context and application | 4,096 bytes each |
| Bridge | 786,432 bytes |
| Signature and package | Pinned signature length and that length plus 112 bytes, respectively. Shorter inputs go to Lean for a verdict. |
| Owner and reader tokens | Exactly 32 bytes each |
| Publication index | 384 bits |
| Principal, generation and reader number | 512 bits each |

The default timeout is 120 seconds. Choose a positive number of seconds
up to 86,400. One deadline covers connect, send and receiving through EOF.
Each verifier call has a separate subprocess timeout. A write followed
by verification can therefore take two timeouts. The service has its
own ten-second transfer deadlines and processes requests serially.
Allow for tree builds and reader reloads. The client caps socket replies
at 4 MiB including LF by default. Only a checkpoint grows with the number
of gaps. To bound memory while allowing longer gap lists, set
`max_checkpoint_bytes` on `Service` to a positive byte count within the
application's budget. The whole line must fit before any coverage is
reported.

## Decide what to do after an error

Invalid arguments or sizes raise `ValueError` before sending anything.
A negative verdict or operational failure raises `cylor.Error`. Branch
on `e.code`. Check `e.may_have_changed` for a possible change to signing,
publication or reader state. It is false for offline and read-only calls.
The client performs **no automatic retries**.

| Code | Effect and next step |
|---|---|
| `unavailable` | No request sent. Check the socket and supervisor. |
| `checkpoint-limit` | No change. The reply exceeded the client budget. Raise `max_checkpoint_bytes` if memory permits and read again before reconciling a receive. |
| `uncertain` | Send or receive failed, timed out, or the service reply was malformed, truncated or unexpected. A write may have committed. Reconcile as below. |
| `halted` | The service failed mid-request and stopped. A reservation or write may have landed. Await supervisor recovery. |
| `stopped`, `busy`, `retired` | No work admitted. Wait for the supervisor or current request. Retirement is permanent. |
| `refused`, `error`, `archive-limit`, `exhausted` | No change. Check credentials, pins, index, reserved context, request format or archive budget. Exhaustion prevents new signatures. |
| `verifier-failure` | Verifier unavailable, timed out, exited unsuccessfully or gave an unusable reply. No verdict. Check the executable. |
| `invalid`, `impossible` | Authentication or genesis failed, or a signed index exceeds its ordinal. Reject the data. |
| `inconclusive` | Comparison established neither agreement nor conflict. Check each endpoint and the bridge. |
| `incomplete`, `authentic`, `gap`, `bad_bridge`, `adoption_error`, `old`, `stale` | No reader advance. Consult the [reader rules](HISTORY.md) and checkpoint before proceeding. |
| `conflict` | Publication leaves the existing record intact. Offline comparison changes nothing. A reader saves conflict evidence, increasing its version and conflict count while keeping its head. |

Verification runs **after** signing or publication. A failed check there
sets `may_have_changed` even for `invalid`, `impossible` or
`verifier-failure`. A failed local check before `receive` sends nothing.

- **Plain signing** has no lookup. Treat a lost signature as spent.
  Signing again is a new decision and can consume another position.
- **Publication** can be read by index and checked with `inspect`.
  Retry only with the same key, application, index and exact document.
  A missing row can coexist with a spent position.
- **Receive** can store evidence even when the head stays still. Read
  the checkpoint again and compare its version, coverage and conflicts
  with the previous checkpoint. Avoid replaying a conflict blindly.
