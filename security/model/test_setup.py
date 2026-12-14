"""Rebuild v3 keys and disclosures from the public §9 seed in both implementations."""
import unittest

import cylor
from test_crypto import ROOT_ID, run


MASTER = bytes(range(64))


class SetupTest(unittest.TestCase):
    def root(self, profile):
        signer = cylor.Signer(MASTER, profile)
        raw = run(["setup", profile], MASTER)
        size = cylor.sizes(profile)[0]
        self.assertEqual(len(raw), size + 64)
        self.assertEqual(raw[:size], signer.PK)
        self.assertEqual(raw[size:], signer.R)
        if profile == 0x22:
            self.assertEqual(raw[size:], ROOT_ID)
        return signer

    def positions(self, signer, path, *indices):
        profile = signer.profile
        slot = signer.slot(path)
        if path:
            # Each call starts with only the seed, profile and slot address.
            self.assertEqual(run(["setup", profile, *path], MASTER), slot.desc)
        _, width, _, leaves, _ = signer.params
        for i in indices:
            with self.subTest(profile=profile, path=path, position=i):
                t, q = divmod(i, leaves)
                raw = run(["position", profile, i, *path], slot.desc, MASTER)
                self.assertEqual(raw, cylor.U32(t) + cylor.U32(q) +
                                 slot.keys[t].public_key + slot.z[i+1])
        run(["position", profile, width, *path], slot.desc, MASTER, error=b"invalid position")

    def test_partial_tree(self):
        signer = self.root(0x00)
        self.positions(signer, (), 0, 511)
        # The other half of the physical tree is unreachable in this slot.
        run(["position", 0, 1023], signer.slot(()).desc, MASTER, error=b"invalid position")
        run(["setup", 0, 0], MASTER, error=b"invalid child")

        # Count from zero across both hashes. Six HMACs (extract, instance,
        # tail and three block seeds) and 512 links precede the first leaf.
        before_tree = 6 * 2 + 512
        # Each of the 131 chains takes a start and 15 three-call steps.
        # The L-tree has 130 joins. Every L-tree or Merkle join takes four calls.
        leaf = 131 * (1 + 15 * 3) + 130 * 4
        first_join = before_tree + 2 * leaf
        root_id = before_tree + 1024 * leaf + 1023 * 4
        for n in (0, first_join, root_id):
            with self.subTest(fail=n):
                # run checks for an error, the injected message and empty stdout.
                run(["setup-fail", n], MASTER, error=f"digest call {n} failed".encode())
        self.assertEqual(run(["setup-fail", root_id + 1], MASTER), signer.PK + signer.R)

    def test_full_tree(self):
        self.positions(self.root(0x01), (), 0, 511, 512, 1023)

    def test_published_and_next_child(self):
        signer = self.root(0x22)
        self.positions(signer, (), 0, 1023, 1024, 2047)
        self.positions(signer, (0,), 0, 1)
        self.positions(signer, (0, 0), 0, 1023, 1024, 2047)
        self.positions(signer, (0, 1), 0)
        run(["position", 0x22, 0, 0, 1], signer.slot((0, 0)).desc, MASTER,
            error=b"wrong endpoint")

    def test_rejections(self):
        for size in (0, 63, 65):
            run(["setup", 0x22], bytes(size), error=b"master seed length")
        for path in ((2048,), (0, 2048), (0, 0, 0)):
            run(["setup", 0x22, *path], MASTER, error=b"invalid child")
        run(["setup", 256], MASTER, error=b"out of bounds")


if __name__ == "__main__":
    unittest.main()
