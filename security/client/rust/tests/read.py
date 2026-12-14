"""Give Python v1 and Rust the same synthetic replies on a private Unix socket."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import cylor_v1 as api


def answer(listener, reply):
    conn, _ = listener.accept()
    with conn:
        conn.settimeout(5)
        request = bytearray()
        while b"\n" not in request:
            part = conn.recv(8192)
            if not part:
                raise AssertionError("truncated request")
            request.extend(part)
        conn.sendall(reply)
        conn.shutdown(socket.SHUT_WR)
        assert not conn.recv(1) and request.count(b"\n") == 1
        return request


def compare(pool, listener, verifier, index, reply, expected):
    service = api.Service(verifier=verifier, run_dir=sys.argv[1], principal=2**512 - 1,
                          generation=17, token=bytes(range(32)))
    python = pool.submit(service.read, index)
    request = answer(listener, reply)
    try:
        row = python.result()
        result = "none" if row is None else f"row {row.package.hex()} {row.skip.hex()}"
    except api.Error as error:
        assert not error.may_have_changed
        result = error.code
    assert result.split()[0] == expected
    # Only synthetic pins and results cross stdout. Compare credentials in memory.
    print(verifier.key.hex(), verifier.app.hex() or "-", index, result, flush=True)
    if answer(listener, reply) != request:
        raise AssertionError("Rust and Python sent different read requests")


def verifier(profile, app, oid=4, blocks=1):
    key = b"\0\0\0\3" + bytes([profile]) + bytes(128)
    key += (oid.to_bytes(4, "big") + bytes(128)) * blocks
    return api.Verifier(executable="unused", key=key, context=b"", app=app, timeout=5)


def row(v, index, digits):
    layout = v._layout
    package = bytearray(layout.package)
    package[:48] = index.to_bytes(48, "big")
    package[48:112] = bytes(range(64))
    package[112] = layout.profile
    skip = bytearray()
    for n, digit in enumerate(digits):
        offset = 113 + n * layout.stride
        encoded = digit.to_bytes(4, "big")
        package[offset:offset + 4] = encoded
        skip.extend(encoded)
    skip.extend(b"\xff" * 64)
    return package, skip


def line(package, skip):
    return f"row {package.hex()} {skip.hex()}\n".encode()


def cases():
    v = verifier(0x11, b"app\0\xff")
    for status in ("none", "refused", "halted", "stopped", "busy", "retired"):
        yield v, 0, status.encode() + b"\n", status
    yield v, 0, b"error unknown request\n", "error"
    for raw in (b"", b"none", b"none extra\n", b"none\r\n", b"none\nextra\n",
                b"none\n!", b"\xff\n", b"row 00 00\n", b"conflict\n", b"exhausted\n"):
        yield v, 0, raw, "uncertain"

    # Ordinal 1026 can exceed the publication index. Check both address digits.
    index = 1025
    package, skip = row(v, index, (1, 2))
    valid = line(package, skip)
    yield v, index, valid, "row"
    yield v, index - 1, valid, "uncertain"
    for raw in (line(package[:-1], skip), line(package + b"x", skip),
                line(package, skip[:-1]), line(package, skip + b"x"),
                line(*row(v, index, (1, 0))), line(*row(v, index, (1, 1024))),
                valid.replace(b"ff", b"FF"), valid[:-1] + b" extra\n"):
        yield v, index, raw, "uncertain"
    for data, offset in ((package, 112), (skip, 3), (skip, 7)):
        data[offset] ^= 1
        yield v, index, line(package, skip), "uncertain"
        data[offset] ^= 1

    v = verifier(255, b"", 6, 16)
    last = 2**384 - 1
    yield v, last, line(*row(v, last, [2**24 - 1] * 16)), "row"


with socket.socket(socket.AF_UNIX) as listener, ThreadPoolExecutor(1) as pool:
    listener.bind(str(Path(sys.argv[1]) / "clients"))
    listener.listen()
    listener.settimeout(5)
    for case in cases():
        compare(pool, listener, *case)
