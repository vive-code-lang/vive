"""Grade the original upstream header parser, registered filters and FFmpeg file/pipe routes."""
from collections import defaultdict
import ctypes as ct
import itertools
import random
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from .products import PRIMARY, SOURCE_ARMS

FILTERS = ("extract_extradata", "extract_extradata=remove=1", "remove_extra", "remove_extra=freq=keyframe",
           "remove_extra=freq=k", "remove_extra=freq=e", "extract_extradata=remove=1,dump_extra")
CLI_FILTERS = (FILTERS[1], FILTERS[2], FILTERS[5], FILTERS[6])
FIELDS = ("total", "start", "payload", "kind", "temporal", "spatial")


class Header(ct.Structure):
    _fields_ = [("ok", ct.c_bool)] + [(name, ct.c_uint64) for name in FIELDS]


def leb(value, groups):
    out = []
    while value or not out or len(out) < groups:
        out.append(value & 127)
        value >>= 7
    return bytes(x | 128 if i < len(out) - 1 else x for i, x in enumerate(out))


def headers(args, movies):
    lib = ct.CDLL(str(args.build / "header-oracle.so"))
    bytep, wordp = ct.POINTER(ct.c_uint8), ct.POINTER(ct.c_uint64)
    ref = lib.reference_fields
    ref.argtypes, ref.restype = [bytep, ct.c_int, wordp], ct.c_int
    vive = lib.vive_av1_obu_header_value
    vive.argtypes, vive.restype = [bytep, ct.c_size_t], Header
    counts = defaultdict(lambda: {"cases": 0, "accepted": 0, "rejected": 0})

    def probe(group, data):
        buf = (ct.c_uint8 * (len(data) + 64))()
        buf[:len(data)] = data
        fields = (ct.c_uint64 * 6)()
        old = ref(buf, len(data), fields)
        result = vive(buf, len(data))
        words = tuple(getattr(result, field) for field in FIELDS)
        if old < 0:
            if old != -1094995529 or result.ok or any(words):
                raise ValueError((group, data[:60].hex(), old, result.ok, words))
        elif not result.ok or words != tuple(fields):
            raise ValueError((group, data[:60].hex(), tuple(fields), result.ok, words))
        row = counts[group]
        row["cases"] += 1
        row["accepted" if result.ok else "rejected"] += 1
        return words[0] if result.ok else 0

    octets = range(256) if args.original else (0, 1, 9, 10, 14, 18, 127, 128, 254, 255)
    for first, second in itertools.product(octets, repeat=2):
        probe("all_header_extension_bytes", bytes((first, second, 0, 0x27, 0x40)))
    for n, first, tail in itertools.product(range(12), (0x0a, 0x0e, 0x12, 0x7e, 0x8a), octets):
        data = bytes([first]) + (b"\x78" if first & 4 else b"") + bytes([0x80]) * n + bytes([tail]) + b"abc"
        probe("bounded_length_groups", data[:n + 2])
    sizes = (0, 1, 2, 7, 127, 128, 255, 256, 16383, 16384) if args.original else (0, 1, 127, 128)
    for groups, size, ext in itertools.product(range(1, 11), sizes, range(2)):
        head = bytes([0x0a | (ext << 2)]) + (b"\xff" if ext else b"")
        digits = leb(size, groups)
        data = head + digits + bytes([0xde]) * size
        for n in sorted({0, 1, len(head), len(head) + len(digits) - 1, len(head) + len(digits), len(data) - 1, len(data)}):
            probe("truncation_and_capacity", data[:n])
    rng = random.Random(60291)
    for _ in range(8000 if args.original else 64):
        probe("mixed_prefixes", rng.randbytes(rng.randrange(65)))
    for movie in movies:
        data = movie.read_bytes()
        pos = struct.unpack_from("<H", data, 6)[0]
        while pos < len(data):
            length = struct.unpack_from("<I", data, pos)[0]
            pos += 12
            packet = data[pos:pos + length]
            pos += length
            offset = 0
            while offset < len(packet):
                size = probe("ivf/" + movie.name, packet[offset:])
                if not size:
                    raise ValueError((movie.name, pos, offset))
                offset += size
    return dict(counts)


def execute(command, data=None):
    p = subprocess.run(command, input=data, capture_output=True)
    return p.returncode, p.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ context", p.stderr)


def stream(binary, movie, filt, stdin, directory):
    paths = [directory / label for label in ("properties", "payload", "side", "elementary")]
    args = [binary, "pipe:0" if stdin else movie, filt, "1", *paths]
    result = execute(args, movie.read_bytes() if stdin else None)
    return (*result, *(p.read_bytes() for p in paths))


def cli(binary, movie, filt, stdin, stdout, directory):
    target = directory / "stream.obu"
    args = [binary, "-nostdin", "-v", "error", "-y", "-threads", "1", "-f", "ivf", "-i",
            "pipe:0" if stdin else movie, "-map", "0:v:0", "-c:v", "copy", "-bsf:v", filt,
            "-f", "obu", "pipe:1" if stdout else target]
    status, body, diagnostics = execute(args, movie.read_bytes() if stdin else None)
    return status, body if stdout else target.read_bytes(), diagnostics


def processes(args, valid, malformed, event, frozen, archived):
    is_cli = event == "cli"
    contexts = [c for c in args.contexts if not is_cli or c in PRIMARY]
    films = valid if is_cli else [*valid, *malformed]
    filters = CLI_FILTERS if is_cli else FILTERS
    if not args.original:
        films = [p for p in films if p.name in ("r210-source.ivf", "decode_model.ivf", "truncated-leb.ivf")]
        filters = (FILTERS[1], FILTERS[6])
    outcome = {}
    for context in contexts:
        root = args.build / "issued" / context
        roles = (*SOURCE_ARMS, *(frozen if context in PRIMARY else ()))
        expected = {(r["movie"], r["filter"], r.get("route", r.get("stdin")), r.get("stdout")): r for r in archived[context]}
        rows = []
        for movie, filt, stdin in itertools.product(films, filters, (False, True)):
            for stdout in ((False, True) if is_cli else (False,)):
                observed = {}
                with TemporaryDirectory(prefix="vive-av1-route-") as tmp:
                    directory = Path(tmp)
                    for role in roles:
                        arm = directory / role
                        arm.mkdir()
                        observed[role] = (cli(root / role / "ffmpeg", movie, filt, stdin, stdout, arm) if is_cli
                                          else stream(root / role / "stream", movie, filt, stdin, arm))
                source, changed = observed["stock"], observed["changed"]
                for role, wire in observed.items():
                    if wire != (changed if role in ("changed", "native") else source):
                        raise ValueError((context, movie.name, filt, stdin, stdout, role))
                if is_cli:
                    row = dict(movie=movie.name, filter=filt, stdin=stdin, stdout=stdout, status=source[0],
                               stock_bytes=len(source[1]), changed_bytes=len(changed[1]), changed_wire=source[1] != changed[1])
                    key = movie.name, filt, stdin, stdout
                else:
                    route = "stdin" if stdin else "file"
                    row = dict(movie=movie.name, filter=filt, route=route, status=source[0], sizes=list(map(len, source[3:])),
                               changed_sizes=list(map(len, changed[3:])), changed_wire=source[3:] != changed[3:])
                    key = movie.name, filt, route, None
                if row != expected[key]:
                    raise ValueError(("original public output", context, row, expected[key]))
                rows.append(row)
        outcome[context] = {"roles": roles, "calls": len(rows) * len(roles), "rows": rows}
    return outcome
