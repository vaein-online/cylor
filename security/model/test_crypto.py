"""Public test inputs for the native Lean package. Run make crypto or make crypto-nist."""
import hashlib
import hmac
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from urllib.request import urlopen

import cylor


SECURITY = Path(__file__).resolve().parents[1]
EXE = SECURITY / "lean/crypto/.lake/build/bin/checkCrypto"
ROOT_ID = bytes.fromhex(
    "cd9ceb68e2a839f9cca3ec35cf6e53bcef0ccc9d59322c782f7c799091ab74fd"
    "858a7239bff12ec1d77da488c98f73f9548dc508b8e8ce40a1c1fe140e1764a4"
)


def run(args, *fields, env=None, error=None):
    data = b"".join(f"{len(x)}\n".encode() + x for x in fields)
    result = subprocess.run([EXE, *map(str, args)], input=data, capture_output=True, env=env)
    if error:
        if not result.returncode or result.stdout or error not in result.stderr:
            raise AssertionError(f"{args} expected {error!r}, got {result}")
    elif result.returncode:
        raise AssertionError(f"{args} failed: {result.stderr!r}")
    return result.stdout


def digest_cases(algo, cases):
    inputs, answers = zip(*cases)
    output = run([algo, len(inputs)], *inputs)
    if len(output) != 64 * len(inputs):
        raise AssertionError(f"{algo} output length {len(output)}")
    for i, expected in enumerate(answers):
        if output[64*i:64*(i+1)] != expected:
            raise AssertionError(f"{algo} case {i+1} ({len(inputs[i])} bytes) failed")


def expand(prk, info, length):
    blocks = [b""]
    while (len(blocks) - 1) * 64 < length:
        blocks.append(hmac.digest(prk, blocks[-1] + info + bytes([len(blocks)]), "sha512"))
    return b"".join(blocks)[:length]


class Seeds:
    """Keep the model's full disclosure chains but skip XMSS tree generation."""

    def __init__(self, sk, prf, pub, height):
        self.material = sk + prf + pub
        self.public_key = cylor.U32(cylor.XMSS_OID[height]) + bytes(64) + pub


class CryptoTest(unittest.TestCase):
    def test_digests(self):
        for algo, hash_fn, empty in [
            ("sha512", hashlib.sha512,
             "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
             "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"),
            ("sha3", hashlib.sha3_512,
             "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
             "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"),
        ]:
            cases = [(b"", bytes.fromhex(empty))]
            for msg in [b"abc", b"\0", b"a\0b\0", bytes(range(256)) * 257]:
                cases.append((msg, hash_fn(msg).digest()))
            digest_cases(algo, cases)

    def test_hmac(self):
        # RFC 4231 cases 1 and 6, including a key longer than a block.
        for key, msg, mac in [
            (b"\x0b" * 20, b"Hi There",
             "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde"
             "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"),
            (b"\xaa" * 131, b"Test Using Larger Than Block-Size Key - Hash Key First",
             "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f352"
             "6b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"),
        ]:
            self.assertEqual(run(["hmac"], key, msg).hex(), mac)
        for n in [0, 63, 64, 127, 128, 129]:
            key = bytes(range(n))
            msg = b"a\0b" if n else b""
            self.assertEqual(run(["hmac"], key, msg), hmac.digest(key, msg, "sha512"))

    def test_hkdf(self):
        # Independently computed with openssl kdf -digest SHA512 -keylen 100
        # -kdfopt hexkey:000102030400 -kdfopt hexsalt:050607000809
        # -kdfopt hexinfo:000a0b000cff HKDF
        ikm, salt, info = map(bytes.fromhex, ("000102030400", "050607000809", "000a0b000cff"))
        prk = run(["extract"], salt, ikm)
        self.assertEqual(run(["expand", 100], prk, info).hex(),
                         "10e2fb8c8858e444533d493163b2426a3ee712d16df46915f780790ac47ea3f5"
                         "eea9acd23fedbe7c9ac600039dbb3151b20b88310e3fcebeb5d81b61dd91acdc"
                         "6e4a5ca61f412e770118d8ef34195f28973129fa8fe2716c66b6780c96946770"
                         "2fb431c3")
        for salt, ikm, info in [(b"", b"", b""), (bytes(range(200)), b"a\0b", b"x\0y")]:
            prk = hmac.digest(salt, ikm, "sha512")
            self.assertEqual(run(["extract"], salt, ikm), prk)
            for size in [0, 1, 63, 64, 65, 128, 129, 255 * 64]:
                self.assertEqual(run(["expand", size], prk, info), expand(prk, info, size))
        for key, size in [(prk, 255 * 64 + 1), (prk[:-1], 1)]:
            run(["expand", size], key, b"", error=b"invalid HKDF parameters")

    def test_v3(self):
        # Only the Merkle roots are fixtures. Recompute all the seeds, links
        # and the identifier. Regenerate the two roots with the Python model:
        # [k.root.hex() for k in Signer(bytes(range(64)), 0x22).slot(()).keys]
        roots = [bytes.fromhex(x) for x in [
            "974282ea34b09929cef84bd528586f0166799295a70f73e601d2e15150c69726"
            "12f470f07a721cf231a0808cc48c83c9d653896aa24ed5c1b68fc20957c59b72",
            "66b664da61920014fe84188f3d3e15357104a33125ce4f418becdae185991186"
            "12c44f50fcb5b99a2ed12660a23e60cf4a439d60a353b2bcd872be333cc413e6",
        ]]

        with patch.object(cylor, "Xmss", Seeds):
            for profile, seed, paths in [
                (0x00, bytes(64), [()]),
                (0x22, bytes(range(64)), [(), (0,), (4, 17), (2047, 2047)]),
            ]:
                signer = cylor.Signer(seed, profile)
                width = signer.params[1]
                for path in paths:
                    slot = signer.slot(path)
                    public_keys = []
                    for t, key in enumerate(slot.keys):
                        for steps in (1, width):
                            out = run(["seeds", profile, t, steps, *path], seed)
                            self.assertEqual(out, signer.prk + signer.N + slot.z[-1] +
                                             key.material + slot.z[width-steps])
                        public_keys.append(cylor.U32(4) + roots[t] + out[-128:-64])
                    if profile == 0x22 and not path:
                        pk = signer.cfg + out[64:128] + out[-64:] + b"".join(public_keys)
                        self.assertEqual(run(["root"], pk), ROOT_ID)

    @patch.object(cylor, "Xmss", Seeds)
    def test_disclosures(self):
        seed = bytes(range(64))
        for profile, pairs in [
            (0x00, [((), 0, 511)]),
            (0x22, [
                ((), 0, 2047),
                ((0,), 0, 1),          # parent positions authorizing the two slots below
                ((0, 0), 1023, 1024),  # new XMSS block, same chain
                ((0, 0), 17, 2047),    # last before rollover
                ((0, 1), 0, 1377),     # first after rollover
            ]),
            (0xF7, [((65535,) * 15, 0, 65535)]),  # deepest slot, 65,536 verifier links
        ]:
            signer = cylor.Signer(seed, profile)
            for path, i, j in pairs:
                with self.subTest(profile=profile, path=path, i=i, j=j):
                    z = signer.slot(path).z
                    out = run(["disclosures", profile, i, j, *path], seed)
                    self.assertEqual(out, z[0] + z[i+1] + z[j+1] + z[i+1])
                    for pos in (i, j):
                        self.assertEqual(run(["verify-disclosure", profile, pos, *path],
                                             signer.N, z[0], z[pos+1]), b"\x01")

    @patch.object(cylor, "Xmss", Seeds)
    def test_disclosure_rollover(self):
        signer = cylor.Signer(bytes(range(64)), 0x22)
        old, new = (0, 0), (0, 1)
        previous, current = signer.slot(old).z, signer.slot(new).z
        # Carrying over the old endpoint or tail fails. Even the correct
        # new disclosure and endpoint fail with the old link domain.
        def verify(profile=0x22, path=new, pos=0, instance=signer.N, point=current[0], r=current[1]):
            return run(["verify-disclosure", profile, pos, *path], instance, point, r)

        self.assertEqual(verify(), b"\x01")
        self.assertEqual(verify(point=previous[0]), b"\x00")
        self.assertEqual(verify(r=previous[-1]), b"\x00")
        self.assertEqual(verify(path=old), b"\x00")
        self.assertEqual(verify(profile=0x32), b"\x00")
        self.assertEqual(verify(pos=1), b"\x00")
        self.assertEqual(verify(instance=bytes(64)), b"\x00")
        altered = current[1][:-1] + bytes([current[1][-1] ^ 1])
        self.assertEqual(verify(r=altered), b"\x00")

    def test_rejections(self):
        for n in [0, 63, 65]:
            run(["seeds", 0, 0, 1], bytes(n), error=b"master seed length")
        run(["seeds", 0, 1, 1], bytes(64), error=b"out of bounds")
        for path in [(2048,), (0, 0, 0)]:
            run(["seeds", 0x22, 0, 1, *path], bytes(64), error=b"invalid slot")

        zero = bytes(64)
        run(["disclosures", 0, 0, 512], zero, error=b"out of bounds")
        run(["verify-disclosure", 0, 512], zero, zero, zero, error=b"out of bounds")
        run(["verify-disclosure", 0, 0], zero, zero, bytes(63), error=b"disclosure length")

    def test_no_provider(self):
        with TemporaryDirectory() as tmp:
            config = Path(tmp) / "null.cnf"
            config.write_text("openssl_conf = init\n[init]\nproviders = providers\n"
                              "[providers]\nnull = no_digests\n[no_digests]\nactivate = 1\n")
            env = dict(os.environ, OPENSSL_CONF=str(config))
            for algo in ("sha512", "sha3"):
                run([algo, 1], b"\0", env=env, error=b"OpenSSL digest failed")
            zero = bytes(64)
            run(["setup", 0x22], zero, env=env, error=b"OpenSSL digest failed")
            run(["verify-disclosure", 0, 0], zero, zero, zero, env=env, error=b"OpenSSL digest failed")
            run(["wots", 0], zero, zero, zero, env=env, error=b"OpenSSL digest failed")
            run(["wots-reconstruct", 0], zero, zero, bytes(8384), env=env,
                error=b"OpenSSL digest failed")
            self.assertEqual(run(["failure"], bytes(64), env=env), b"")


class WotsTest(unittest.TestCase):
    def check_leaf(self, sk, pub, leaf, digest):
        ds = cylor.digits(digest)
        out = run(["wots", leaf], sk, pub, digest)
        self.assertEqual(len(out), 131 + 2 * 8384)
        self.assertEqual(out[:131], bytes(ds))
        sig, pk = out[131:131+8384], out[131+8384:]
        seed = cylor.Pub(pub)
        for j, d in enumerate(ds):
            x = cylor.wots_sk(sk, pub, leaf, j)
            span = slice(64*j, 64*(j+1))
            self.assertEqual(sig[span], seed.chain(x, 0, d, leaf, j), f"signature chain {j}")
            self.assertEqual(pk[span], seed.chain(x, 0, 15, leaf, j), f"public key chain {j}")
        self.assertEqual(run(["wots-reconstruct", leaf], pub, digest, sig), pk)
        return sig, pk

    def test_boundaries(self):
        # Explicit checksum expectations at both extremes and the nibble carries.
        sk, pub = bytes(range(64)), bytes(range(64, 128))
        for leaf, digest, checksum in [
            (0, bytes(64), 0x780),
            (1, b"\xff"*64, 0),
            (2, b"\x0f" + b"\xff"*63, 15),
            (3, b"\x0e" + b"\xff"*63, 16),
            (4, bytes(8) + b"\x0f" + b"\xff"*55, 255),
            (5, bytes(8) + b"\x0e" + b"\xff"*55, 256),
            (1023, bytes.fromhex("0123456789abcdef")*8, 960),
            (2**20 - 1, b"\xf0"*64, 960),
        ]:
            with self.subTest(leaf=leaf):
                self.assertEqual(cylor.digits(digest)[128:], [int(x, 16) for x in f"{checksum:03x}"])
                self.check_leaf(sk, pub, leaf, digest)

    @patch.object(cylor, "Xmss", Seeds)
    def test_published_wots(self):
        # v3 §9. For each path, take H_msg(r, root, 0, input) and SHA-512
        # of bytes [68:8452] of that XMSS signature. Skip tree building here.
        signer = cylor.Signer(bytes(range(64)), 0x22)
        for path, digest, expected in [
            ((), "bbaf1f362d72506cc84bc94076527dfdee3bfc6a26da82b3b49dc8755b982e87"
                 "59133e89d3e0dc44c35bbcd272180d4b2d6406dee16e82f6d92331b3610fd8c4",
             "4f5169f6aae3c7bc9d968e7b9703e44f6e9bd80acb5c0bc71fe233a375376cc5"
             "c8cc203deccdac20bbdc6fda6d39c6e5d723b9aeb24d8a115c815cefa1615d9f"),
            ((0,), "39102adc72408c0c89215adb109bb81205c1819aeb791dfcd1ec073d618c9e71"
                   "9f381436c5908b8f1a88c245748d8fc65563515a3589ee37c05034bf839ae1f2",
             "098513847300cd4ade25b86d10a7d638ffe57843661863311de59ff95c818f38"
             "abf793863c3f27dc3ab073687697df9d5e7f880abdc364ed739a3d246b1421ac"),
            ((0, 0), "47d98e271d1ecb7fe23c0f0c7e7fd81d5888c0c0758a4fbe5125480ebd1a2aee"
                     "4426f624ec9ce7b0caad7a68c1a7b60b9802ac1a7d8cf7aca0f9b1d9732e64c0",
             "ff0c918a3e5a72185841b2a1980774f7290183945137256a9e288fd3856efcab"
             "b77b9fbf36e9c9a07fd668eee106b9b4ca8d78237304afb828b28146a2fda124"),
        ]:
            with self.subTest(path=path):
                material = signer.slot(path).keys[0].material
                sig, _ = self.check_leaf(material[:64], material[-64:], 0, bytes.fromhex(digest))
                self.assertEqual(cylor.sha512(sig).hex(), expected)

    def test_hash_trace(self):
        # Observe the model's original expansion and chaining operations.
        # PRF normally absorbs the hash prefix once in Pub.__init__.
        sk, pub, leaf = bytes(range(64)), bytes(range(64, 128)), 0xABCDE
        trace = run(["wots-trace", leaf], sk, pub)
        offset = 0
        sha512 = cylor.sha512

        def compare(data, result):
            nonlocal offset
            end = offset + len(data) + len(result)
            self.assertEqual(trace[offset:end], data + result, f"trace offset {offset}")
            offset = end
            return result

        class TracedPub(cylor.Pub):
            def prf(self, adrs):
                return compare(cylor.PAD[3] + self.seed + adrs, super().prf(adrs))

        seed = TracedPub(pub)
        with patch.object(cylor, "sha512", lambda data: compare(data, sha512(data))):
            for j in range(131):
                seed.chain(cylor.wots_sk(sk, pub, leaf, j), 0, 15, leaf, j)
        self.assertEqual(offset, len(trace))

    def test_reconstruction_inputs(self):
        sk, pub, digest = bytes(range(64)), bytes(range(64, 128)), bytes(range(128, 192))
        sig, pk = self.check_leaf(sk, pub, 17, digest)
        for leaf, seed, msg, data in [
            (18, pub, digest, sig), (17, sk, digest, sig), (17, pub, bytes(64), sig),
            (17, pub, digest, sig[:-1] + bytes([sig[-1] ^ 1])),
        ]:
            self.assertNotEqual(run(["wots-reconstruct", leaf], seed, msg, data), pk)
        for data in (sig[:-1], sig + b"\0"):
            run(["wots-reconstruct", 17], pub, digest, data, error=b"WOTS+ signature length")
        for n in (63, 65):
            run(["wots", 17], bytes(n), pub, digest, error=b"secret seed length")
            run(["wots", 17], sk, bytes(n), digest, error=b"public seed length")
            run(["wots-reconstruct", 17], pub, bytes(n), sig, error=b"digest length")
        run(["wots", 2**20], sk, pub, digest, error=b"out of bounds")


def nist():
    """Every byte-aligned AFT case in the two pinned ACVP projections."""
    base = ("https://raw.githubusercontent.com/usnistgov/ACVP-Server/"
            "c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files")
    for name, algo, count, checksum in [
        ("SHA2-512-1.0", "sha512", 1024, "2b514c517a2ef150d240efc52fdb2c4127925f0b4291b5a5b9153515e0ec7478"),
        ("SHA3-512-2.0", "sha3", 86, "b0521468a178f7fd362d63319aa69b708885d08f0c71cee99ac70729f5bdf64b"),
    ]:
        path = SECURITY / ".build" / f"{name}.json"
        if path.exists():
            data = path.read_bytes()
        else:
            with urlopen(f"{base}/{name}/internalProjection.json", timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != checksum:
            raise ValueError(f"{name} fixture checksum mismatch")
        if not path.exists():
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        cases = []
        for group in json.loads(data)["testGroups"]:
            if group["testType"] != "AFT":
                continue
            for test in group["tests"]:
                if test["len"] % 8 == 0:
                    msg = bytes.fromhex(test["msg"])
                    if len(msg) * 8 != test["len"]:
                        raise ValueError(f"{name} bad input length at {test['tcId']}")
                    cases.append((msg, bytes.fromhex(test["md"])))
        if len(cases) != count:
            raise ValueError(f"{name} expected {count} byte-aligned cases")
        digest_cases(algo, cases)
        print(f"PASS  {name} through Lean: {count} byte-aligned NIST cases")


if __name__ == "__main__":
    if sys.argv[1:] == ["--nist"]:
        nist()
    else:
        unittest.main()
