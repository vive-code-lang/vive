"""Compare the registered LCEVC parser and its metadata updates with FFmpeg 8.1.1."""
import argparse
import itertools
import os
from pathlib import Path
import random
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PADDING = 64


def bits(fields):
    text = "".join(f"{value:0{width}b}" for width, value in fields)
    return int(text.ljust((len(text) + 7) // 8 * 8, "0"), 2).to_bytes((len(text) + 7) // 8, "big")


def block(kind, payload):
    size = len(payload)
    head = bytes([(size << 5) | kind]) if size < 6 else bytes([0xe0 | kind, size])
    return head + payload


def global_config(resolution, depth, chroma, processed=0, temporal=0, upsample=0, filtering=0, tiles=0):
    fields = [(1, processed), (6, resolution), (1, 0), (2, chroma), (2, 0), (2, depth)]
    if resolution == 63:
        fields += [(1, temporal), (3, 0), (3, upsample), (1, filtering), (4, 0), (2, tiles), (4, 0)]
        for include, width in ((processed, 4), (temporal, 8), (upsample, 64), (filtering, 8),
                               (tiles == 3, 32), (tiles, 8)):
            if include:
                fields.append((width, 0))
        fields += [(16, 1297), (16, 741)]
    return block(1, bits(fields))


def nal(kind, payload):
    return bytes([0x41 | kind << 1, 0xff]) + payload + b"\x80"


def records(values):
    return b"".join(struct.pack(">I", len(value)) + value for value in values)


def corpus():
    sequence = block(0, b"\xb6")
    cases = [nal(29, sequence + global_config(r, d, c))
             for r, d, c in itertools.product(range(63), range(4), range(4))]
    for options in itertools.product(range(2), range(2), (0, 1, 7), range(2), range(4)):
        cases.append(nal(28, global_config(63, 3, 2, *options) + sequence))
    template = nal(29, sequence + global_config(63, 2, 1, 1, 1, 7, 1, 3))
    cases.extend(template[:i] for i in range(len(template)))
    cases.extend(nal(29, sequence + bytes([lead]) + tail) for lead in range(256)
                 for tail in (b"", b"\xff" * 10, b"\x81\x03\x3c"))
    randoms = random.Random(2645)
    cases.extend(nal(28, randoms.randbytes(randoms.randrange(64))) for _ in range(2048))
    return cases


def link_flags(build):
    flags = []
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        key, _, value = line.partition("=")
        if key in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
            flags.extend(shlex.split(value))
    return flags


def probe(cc, tmp, build, library, checked):
    src = (build / "src").resolve()
    relative = Path("libavcodec/lcevc_parser.c")
    flags = []
    if checked:
        overlay = tmp / "overlay"
        (overlay / relative).parent.mkdir(parents=True)
        (overlay / relative).write_bytes((src / relative).read_bytes())
        subprocess.run(["git", "apply", "--include=" + str(relative), HERE / "ffmpeg.patch"],
                       cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)}, check=True)
        flags = ["-I", overlay, "-I", HERE, "-DCONFIG_LIBVIVE_LCEVC_PARSER=1"]
    name = tmp / ("checked-probe" if checked else "stock-probe")
    libs = [build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a"]
    # The minimal upstream LCEVC-only parser selection omits the common
    # splitter object. Use the exact pinned implementation in that control.
    common = src / "libavcodec/h2645_parse.c"
    subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", build, "-I", src, "-I", src / "libavcodec",
                    HERE / "probe.c", common, *([library] if checked else []), *libs, *link_flags(build), "-o", name],
                   check=True)
    return name


def registered_probe(cc, tmp, build):
    names = set(subprocess.check_output(["nm", "-u", build / "libavcodec/lcevc_parser.o"], text=True).split())
    for worker in ("frame_end", "metadata", "parser"):
        symbol = "vive_lcevc_" + worker
        if not {symbol, "_" + symbol} & names:
            raise ValueError(f"LCEVC registration did not import {symbol}")
    exe = tmp / "installed"
    subprocess.run([cc, "-std=c11", "-O2", "-DVIVE_LCEVC_PUBLIC_ONLY", "-I", build, "-I", build / "src",
                    HERE / "probe.c", build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *link_flags(build), "-o", exe], check=True)
    return exe


def run(build, library, samples, cc, registered=None):
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        programs = [probe(cc, tmp, build, library, checked) for checked in (False, True)]

        def compare(mode, values):
            data = records(values)
            a, b = [subprocess.check_output([p, mode], input=data) for p in programs]
            if a != b:
                if mode == "metadata":
                    at = next(i for i, (x, y) in enumerate(zip(a.splitlines(), b.splitlines())) if x != y)
                    raise ValueError(f"metadata record {at}: {values[at][:-PADDING].hex()}, "
                                     f"stock={a.splitlines()[at]!r}, Surface={b.splitlines()[at]!r}")
                raise ValueError(f"public parser output differs for {mode} with {len(values)} records")
            return a

        cases = corpus()
        randoms = random.Random(8)
        observations = compare("metadata", [data + randoms.randbytes(PADDING) for data in cases])
        if len(observations.splitlines()) != len(cases):
            raise ValueError("incomplete metadata run")
        if registered:
            programs[1] = registered_probe(cc, tmp, registered)
        public = 0
        sources = [b"".join(b"\0\0\1" + cases[i] for i in (0, 8, 688, 755, 1))]
        sources += [p.read_bytes() for p in samples]
        for stream in sources:
            for size in (1, 2, 3, 17, 127, len(stream)):
                compare("stream", [b"", *(stream[i:i+size] for i in range(0, len(stream), size)), b"", b""])
                public += 1
            compare("complete", [b"", stream, b""])
            public += 1
        for width in range(1, 5):
            packets = [v for v in cases[::97] if len(v) < 256]
            prefix = lambda v: len(v).to_bytes(width, "big") + v
            extra = bytes([1, 0, 0, 0, (width - 1) << 6])
            compare("complete", [extra, b"".join(map(prefix, packets)), *map(prefix, packets), b""])
            public += 1
        print(f"{len(cases)} metadata comparisons and {public} public parser histories match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("library", type=Path)
    cli.add_argument("samples", type=Path, nargs="*")
    cli.add_argument("--registered", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    run(args.stock.resolve(), args.library.resolve(), args.samples, args.cc,
        args.registered and args.registered.resolve())
