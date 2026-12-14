"""Check the public observations in symbolic/*.vp on real bytes. Run make symbolic."""
import multiprocessing
from pathlib import Path
from secrets import token_bytes
from tempfile import TemporaryDirectory
from unittest import TestCase, main

from cylor import F, Signer, link_fn, path, sha3_512, sizes
from history import HEADER, History, Record, index, randomized_document
from history_store import Reader


class SymbolicTest(TestCase):
    def test_public_values_and_reader_coverage(self):
        profile = 0x10
        signer = Signer(token_bytes(64), profile)
        history = History(signer.PK, b"bridge demonstration")
        addresses = [(0, 0), (0, 1), (0, 2), (0, 511), (1, 0), (1, 509), (1, 510)]
        rows, skips = [], []
        head = history.genesis
        for k, address in enumerate(addresses):
            document = (randomized_document(b"same") if k in (4, 5)
                        else f"record {k}".encode())
            context = history.context(k, head.commitment)
            signature = signer.sign_at(address, context, document)
            row = Record(document, index(k) + head.commitment + signature)
            entry = history.inspect(row)
            if k in (4, 5):
                digest = sha3_512(F(b"history-document-v2", history.root, context, document))
                self.assertEqual(entry.skip, path(address) + digest)
            rows.append(row)
            skips.append(entry.skip)
            head = entry.after

        # Depth two has one parent certificate before the bottom position.
        _, _, descriptor, xmss = sizes(profile)
        offset = HEADER + 1 + (68 + descriptor + xmss) + 4
        current = rows[6].package[offset:offset + 64]
        earlier = rows[5].package[offset:offset + 64]
        cfg, instance = history.pk[:5], history.pk[5:69]
        self.assertEqual(link_fn(cfg, instance, (1,))(current), earlier)
        self.assertNotEqual(rows[4].document, rows[5].document)

        with TemporaryDirectory() as tmp:
            with Reader(Path(tmp) / "reader", history, create=True) as reader:
                for row in rows[:4]:
                    self.assertEqual(reader.receive(row), "linked")
                bridge = skips[4] + skips[5]
                context4 = history.context(4, reader.head.commitment)
                skip4 = bridge[:history.skip_size]
                recovered5 = history.step(skip4[:-64], context4, skip4[-64:])
                self.assertEqual(recovered5, history.inspect(rows[5]).before)
                self.assertEqual(reader.receive(rows[6], bridge), "bridged")
                self.assertEqual(reader.head, head)
                checkpoint = reader.checkpoint()
                self.assertEqual(checkpoint.skipped, ((4, 6),))
                self.assertEqual(checkpoint.verified_prefix, 4)
                self.assertFalse(checkpoint.complete)


if __name__ == "__main__":
    if "fork" in multiprocessing.get_all_start_methods():
        multiprocessing.set_start_method("fork")
    main()
