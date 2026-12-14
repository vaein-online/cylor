"""Python application interface v1 for Cylor v3 and history revision 2.

See CLIENT.md for the trust boundary, failure codes and recovery rules.
No supervision, retries, key discovery or document storage.
"""
from dataclasses import dataclass, field
import os
from pathlib import Path
import socket
import subprocess
import time


class Error(Exception):
    """A negative verdict or a failed operation. Only the code is printed."""

    def __init__(self, code: str, *, may_have_changed: bool = False):
        super().__init__(code)
        self.code = code
        self.may_have_changed = may_have_changed


@dataclass(frozen=True)
class Record:
    document: bytes
    package: bytes


@dataclass(frozen=True)
class Row:
    package: bytes
    skip: bytes


@dataclass(frozen=True)
class Endpoint:
    index: int
    before: bytes
    after: bytes
    ordinal: int


@dataclass(frozen=True)
class Checkpoint:
    version: int
    count: int
    commitment: bytes
    next_ordinal: int
    verified_prefix: int
    adopted: int | None
    gaps: tuple[tuple[int, int], ...]
    retained: int
    conflicts: int

    @property
    def complete(self) -> bool:
        return self.count == self.verified_prefix


def _require(condition):
    if not condition:
        raise ValueError("invalid field or size")


def _path(value):
    _require(isinstance(value, (Path, str)) and value and b"\0" not in os.fsencode(value))
    return Path(value).absolute()


def _uint(n, bits=512):
    _require(type(n) is int and 0 <= n < 1 << bits)
    return str(n)


def _hex(data, limit):
    _require(type(data) is bytes and len(data) <= limit)
    return data.hex() or "-"


def _document(data):
    return _hex(data, 1048576)


def _bridge(data):
    if data is None:
        return "-"
    value = _hex(data, 786432)
    return value if data else "."


def _line(*words):
    return (" ".join(words) + "\n").encode("ascii")


def _reply(raw):
    _require(raw.endswith(b"\n") and raw.count(b"\n") == 1)
    words = raw[:-1].decode("ascii").split(" ")
    _require(all(word and word.isprintable() for word in words))
    return words


def _number(word):
    _require(len(word) <= 155 and word.isdecimal())
    n = int(word)
    _require(_uint(n) == word)
    return n


def _binary(word, size):
    _require(len(word) == size * 2)
    data = bytes.fromhex(word)
    _require(data.hex() == word)
    return data


class _Layout:
    """Only lengths and positions from v3 §§3, 7. Lean checks the signatures."""

    def __init__(self, key):
        _require(type(key) is bytes and len(key) >= 5 and key[:4] == b"\0\0\0\3")
        self.profile = key[4]
        self.depth = 1 + (self.profile >> 4)
        self.width = 1 << (9 + (self.profile & 15))
        self.capacity = self.width ** self.depth
        h, oid = ((20, 6) if self.width >= 2**20 else
                  (16, 5) if self.width >= 2**16 else (10, 4))
        descriptor = 64 + 132 * max(1, self.width >> h)
        _require(len(key) == 69 + descriptor)
        for pos in range(133, len(key), 132):
            _require(key[pos:pos+4] == oid.to_bytes(4, "big"))
        xmss = 68 + 64 * (131 + h)
        self.stride = 68 + xmss + descriptor
        self.signature = 1 + self.depth * self.stride - descriptor
        self.package = 112 + self.signature
        self.skip = 4 * self.depth + 64

    def address(self, signature):
        _require(len(signature) == self.signature and signature[0] == self.profile)
        digits = tuple(int.from_bytes(signature[i:i+4], "big")
                       for i in range(1, len(signature), self.stride))
        _require(all(i < self.width for i in digits))
        return digits

    def ordinal(self, package):
        n = 0
        for i in self.address(package[112:]):
            n = n * self.width + i
        return n


@dataclass(frozen=True, kw_only=True)
class Verifier:
    executable: Path | str
    key: bytes
    context: bytes
    app: bytes
    timeout: float = 120
    _layout: _Layout = field(init=False, repr=False, compare=False)

    def __post_init__(self):
        object.__setattr__(self, "executable", _path(self.executable))
        object.__setattr__(self, "_layout", _Layout(self.key))
        _hex(self.context, 4096)
        _hex(self.app, 4096)
        _require(type(self.timeout) in (int, float) and 0 < self.timeout <= 86400)

    def _offline(self, parse, *words):
        try:
            proc = subprocess.run([self.executable, "offline", self.key.hex()],
                                  input=_line(*words), stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, timeout=self.timeout, check=True)
            return parse(*_reply(proc.stdout))
        except (OSError, subprocess.SubprocessError, ValueError, TypeError):
            raise Error("verifier-failure") from None

    def verify(self, document: bytes, signature: bytes) -> tuple[int, ...]:
        def parse(status, address=None):
            if status == "invalid" and address is None:
                raise Error(status)
            _require(status == "valid" and address is not None)
            digits = tuple(map(_number, address.split("/")))
            _require(digits == self._layout.address(signature))
            return digits

        return self._offline(parse, "verify", _hex(self.context, 4096), _document(document),
                             _hex(signature, self._layout.signature))

    def _record(self, record):
        _require(type(record) is Record)
        return _document(record.document), _hex(record.package, self._layout.package)

    def inspect(self, record: Record) -> Endpoint:
        def parse(status, *fields):
            if status in ("invalid", "impossible") and not fields:
                raise Error(status)
            _require(status == "verified")
            k, before, after, ordinal = fields
            result = Endpoint(_number(k), _binary(before, 64), _binary(after, 64), _number(ordinal))
            _require(result.index == int.from_bytes(record.package[:48], "big")
                     and result.before == record.package[48:112])
            _require(result.index <= result.ordinal == self._layout.ordinal(record.package))
            return result

        return self._offline(parse, "inspect", _hex(self.app, 4096), *self._record(record))

    def compare(self, left: Record, right: Record, bridge: bytes | None = None) -> str:
        def parse(status):
            if status in ("conflict", "inconclusive"):
                raise Error(status)
            _require(status == "agree")
            return status

        return self._offline(parse, "compare", _hex(self.app, 4096), *self._record(left),
                             *self._record(right), _bridge(bridge))


@dataclass(frozen=True)
class Reader:
    number: int
    token: bytes = field(repr=False)
    mode: str

    def __post_init__(self):
        _uint(self.number)
        _require(type(self.token) is bytes and len(self.token) == 32)
        _require(type(self.mode) is str and self.mode in ("compact", "archive"))


def _checkpoint(fields, capacity, mode):
    version, count, commitment, limit, prefix, adoption, ranges, kept, conflicts = fields
    count, limit = _number(count), _number(limit)
    _require(count <= limit <= capacity and bool(count) == bool(limit))
    adopted = None if adoption == "-" else _number(adoption)
    if adopted is not None:
        _require(0 < adopted < count)
    skipped = adopted or 0
    start = 0 if adopted is None else adopted + 1
    gaps = []
    if ranges != "-":
        for pair in ranges.split(","):
            a, b = map(_number, pair.split(":"))
            _require(start <= a < b < count)
            gaps.append((a, b))
            skipped += b - a
            start = b + 1
    expected = 0 if adopted else gaps[0][0] if gaps else count
    accepted = count - skipped
    _require(_number(prefix) == expected)
    _require(_number(kept) == (accepted if mode == "archive" else min(1, accepted)))
    _require(_number(version) == accepted + _number(conflicts))
    return Checkpoint(_number(version), count, _binary(commitment, 64), limit, expected,
                      adopted, tuple(gaps), _number(kept), _number(conflicts))


@dataclass(frozen=True, kw_only=True)
class Service:
    verifier: Verifier
    run_dir: Path | str
    principal: int
    generation: int
    token: bytes = field(repr=False)
    max_checkpoint_bytes: int = 4194304

    def __post_init__(self):
        _require(type(self.verifier) is Verifier)
        object.__setattr__(self, "run_dir", _path(self.run_dir))
        _uint(self.principal)
        _uint(self.generation)
        _require(type(self.max_checkpoint_bytes) is int and self.max_checkpoint_bytes > 0)
        _require(type(self.token) is bytes and len(self.token) == 32)

    def _exchange(self, request, *, checkpoint):
        deadline = time.monotonic() + self.verifier.timeout

        def remaining():
            seconds = deadline - time.monotonic()
            if seconds <= 0:
                raise TimeoutError
            return seconds

        # Exactly one connection. Even a sendall failure may follow delivery.
        sent = False
        try:
            with socket.socket(socket.AF_UNIX) as sock:
                sock.settimeout(remaining())
                sock.connect(str(Path(self.run_dir) / "clients"))
                sock.settimeout(remaining())
                sent = True
                sock.sendall(request)
                data = bytearray()
                while True:
                    sock.settimeout(remaining())
                    part = sock.recv(65536)
                    if not part:
                        return _reply(data)
                    data.extend(part)
                    if checkpoint:
                        if len(data) > self.max_checkpoint_bytes:
                            raise Error("checkpoint-limit")
                    else:
                        _require(len(data) <= 4194304)
        except OSError:
            if not sent:
                raise Error("unavailable") from None
            raise

    def _request(self, verb, parse, *args):
        request = _line(str(self.principal), str(self.generation), self.token.hex(), verb, *args)
        writing = verb in ("plain", "publish", "receive")
        try:
            words = self._exchange(request, checkpoint=verb == "checkpoint")
            status = words[0]
            if len(words) == 1:
                if status in ("refused", "busy", "stopped", "retired", "halted"):
                    raise Error(status, may_have_changed=writing and status == "halted")
                if status == "exhausted" and verb in ("plain", "publish"):
                    raise Error(status)
                if status == "archive-limit" and verb in ("checkpoint", "receive"):
                    raise Error(status)
                if status == "conflict" and verb in ("publish", "receive"):
                    raise Error(status, may_have_changed=verb == "receive")
            elif status == "error":
                raise Error("error")
            return parse(*words)
        except (OSError, ValueError, TypeError):
            raise Error("uncertain", may_have_changed=writing) from None

    def plain(self, document: bytes) -> bytes:
        def parse(status, raw):
            _require(status == "signature")
            return _binary(raw, self.verifier._layout.signature)

        sig = self._request("plain", parse, _hex(self.verifier.context, 4096), _document(document))
        try:
            self.verifier.verify(document, sig)
        except Error as e:
            raise Error(e.code, may_have_changed=True) from None
        return sig

    def publish(self, index: int, document: bytes) -> bytes:
        def parse(status, raw):
            _require(status == "package")
            package = _binary(raw, self.verifier._layout.package)
            _require(int.from_bytes(package[:48], "big") == index)
            return package

        package = self._request("publish", parse, _hex(self.verifier.app, 4096),
                                _uint(index, 384), _document(document))
        try:
            self.verifier.inspect(Record(document, package))
        except Error as e:
            raise Error(e.code, may_have_changed=True) from None
        return package

    def read(self, index: int) -> Row | None:
        def parse(status, *fields):
            if status == "none" and not fields:
                return None
            _require(status == "row")
            raw, entry = fields
            layout = self.verifier._layout
            package, skip = _binary(raw, layout.package), _binary(entry, layout.skip)
            _require(int.from_bytes(package[:48], "big") == index <= layout.ordinal(package))
            address = b"".join(i.to_bytes(4, "big") for i in layout.address(package[112:]))
            _require(skip[:-64] == address)
            return Row(package, skip)

        return self._request("read", parse, _hex(self.verifier.app, 4096), _uint(index, 384))

    def _reader(self, reader):
        _require(type(reader) is Reader)
        return str(reader.number), reader.token.hex(), _hex(self.verifier.app, 4096), reader.mode

    def checkpoint(self, reader: Reader) -> Checkpoint:
        def parse(status, *fields):
            _require(status == "checkpoint")
            return _checkpoint(fields, self.verifier._layout.capacity, reader.mode)

        return self._request("checkpoint", parse, *self._reader(reader))

    def receive(self, reader: Reader, record: Record, bridge: bytes | None = None, *,
                adopt: bool = False, require_full: bool = False) -> str:
        def parse(status):
            if status in ("invalid", "impossible", "authentic", "gap", "bad_bridge",
                          "incomplete", "adoption_error", "stale", "old"):
                raise Error(status)
            _require(status in ("linked", "bridged", "adopted"))
            _require(not require_full or status == "linked")
            _require((status == "adopted") == adopt)
            if status == "linked":
                _require(not bridge)
            elif status == "adopted":
                _require(bridge is None and endpoint.index > 0)
            else:
                _require(bridge)
                entries, remainder = divmod(len(bridge), self.verifier._layout.skip)
                _require(not remainder and entries <= endpoint.index)
            return status

        _require(type(adopt) is bool and type(require_full) is bool)
        flags = ("a" if adopt else "") + ("f" if require_full else "")
        args = (*self._reader(reader), *self.verifier._record(record), _bridge(bridge), flags or "-")
        endpoint = self.verifier.inspect(record)
        return self._request("receive", parse, *args)
