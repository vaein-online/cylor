# What can a reader reconstruct?

A reader verifies records 0 through 3, skips 4 and 5, then checks record 6
with a bridge. It reaches the publisher's commitment `C[7]`. It can
reconstruct both the intermediate commitment `C[5]` and, in this example,
record 5's disclosure. **Its verified prefix still ends at record 3.**

## Run the checks

Use Make, Python 3.10+ and Rust 1.98+ with Cargo. Run this command from
the repository root.

```sh
make -C security symbolic
```

The first build fetches the [Verifpal 1.6.9](https://github.com/symbolicsoft/verifpal/tree/da98c2f304ff65bc3bfb18360072987863fb0b9e)
library at the commit in [Cargo.toml](Cargo.toml) and the dependencies
in [Cargo.lock](Cargo.lock). Once cached, use `CARGO_NET_OFFLINE=true make -C security symbolic`.
The target needs neither a Verifpal executable nor a Lean build.

The [runner](check.rs) checks each model at one and two sessions.
Each session has an independent root. Both models expect `e0c0c0c0c0c1`.
Read the pairs in query order.

| Model | Equal values (`e0`) | Four values the observer cannot derive in the model (`c0` each) | Public control (`c1`) |
|---|---|---|---|
| [Disclosure](disclosure.vp) | The earlier disclosure and the reader's reconstruction | Master seed, slot A's two private block seeds, slot B's unreleased tail | Slot B's earlier disclosure |
| [Bridge](bridge.vp) | Publisher and reader commitments after record 6 | Two fresh random values and two exact wrapped documents | `C[5]` |

The last confidentiality query **must fail**. It checks that the observer
can derive the public control without receiving it directly. A changed
code or a model error fails the target. To inspect individual results
with the optional [CLI](https://verifpal.com/docs/cli/), run
`verifpal verify security/symbolic/bridge.vp --sessions 2`.

## Compare with the reference

The [Python test](../model/test_symbolic.py) uses a disposable profile
`0x10` root. It verifies the real signature bytes and checks the two
reconstructions against record 5, which the reader never receives.

- **Disclosure.** Record 3 finishes slot A. Records 5 and 6 use positions
  509 and 510 of slot B. One link from the latter disclosure gives the
  former. The model includes just the ends of these chains. Compare the
  derivation labels and paths with [Seeds.lean](../lean/Cylor/Seeds.lean)
  and the general link relation with [Disclosure.gap](../lean/Cylor/Disclosure.lean).
- **Bridge.** Two independent random values wrap the same public body.
  The test checks that each skip entry consists of the address and the
  [revision 2 document digest](../../docs/cylor-xmss-history.md#construction-and-wire-format).
  The reader records the skipped range `[4, 6)` even though its head
  matches the publisher's. The body is known from the start. The model
  makes no claim that randomization encrypts it.

These are hand-written [passive models](https://verifpal.com/docs/analysis/).
They assume ideal hashing and key derivation and represent frames as
structured tuples. The bridge starts with a pinned key and checkpoint.
Its single signature represents the verified root, address, context and
document. It omits the XMSS records and disclosure field. The checks give
no cryptographic security bound. See [accepted histories](../ACCEPTED.md)
for the proofs about evidence and [protected state](../BACKEND.md) for
the allocation and recovery assumptions.
