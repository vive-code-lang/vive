"""Compare the three public AVBSFs, their packet references and source interventions."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from bsf.annexb_controls import edit, source_tree
from bsf.picture_metadata.build import DV, HAP, PRORES, library
from upstream.build import prepare

MODES = "usrf"


@dataclass
class Case:
    name: str
    payload: bytes
    output: bytes | None
    write: bool = False
    offset: int = 0

    def expected(self, mode):
        if mode == "f" and self.write:
            return "ENOMEM - - 1"
        if self.output is None:
            return "INVALID - - 1"
        backing = "copy" if self.write and mode in "sr" else str(self.offset)
        unchanged = int(not (self.write and mode == "u" and self.output != self.payload))
        return f"OK {backing} {self.output.hex()} {unchanged}"


def prores_groups():
    short = b"\0" * 4 + b"icpf" + b"\0\x1c" + bytes(range(10, 28))
    options = {
        "": (-1, -1, -1),
        "color_primaries=bt2020:color_trc=smpte2084:colorspace=bt2020nc": (9, 16, 9),
        "color_primaries=unknown:color_trc=unknown:colorspace=unknown": (0, 0, 0),
        "color_trc=arib-std-b67": (-1, 18, -1),
        "colorspace=smpte170m": (-1, -1, 6),
    }
    for primaries in (1, 5, 6, 11, 12):
        options[f"color_primaries={primaries}:colorspace=bt709"] = (primaries, -1, 1)
    for opts, values in options.items():
        cases = []
        for name, sample in (("minimum", short), ("trailing", short + b"after the frame"),
                             ("long-declared-header", short[:8] + b"\xff\xff" + short[10:])):
            output = bytearray(sample)
            for i, value in enumerate(values, 22):
                if value != -1:
                    output[i] = value
            cases.append(Case(name, sample, bytes(output), write=True))
        for n in (0, 3, 9, 24, 27):
            cases.append(Case(f"short-{n}", short[:n], None, write=True))
        cases.extend((Case("bad-magic", short[:4] + b"ICPF" + short[8:], None, write=True),
                      Case("short-header", short[:8] + b"\0\x1b" + short[10:], None, write=True)))
        yield "prores_metadata", opts, "OK", cases
    for primaries in (2, 3, 4, 7, 8, 10):
        yield "prores_metadata", f"color_primaries={primaries}", "EINVAL", []
    for matrix in (2, 3, 4, 5, 7, 8):
        yield "prores_metadata", f"colorspace={matrix}", "EINVAL", []
    yield "prores_metadata", "color_trc=255", "ERANGE", []


def section(kind, body, extended=False):
    size = len(body)
    header = (0 if extended else size).to_bytes(3, "little") + bytes([kind])
    return header + (size.to_bytes(4, "little") if extended else b"") + body


def hap_groups():
    rgb = section(0xbf, b"color")
    alpha = section(0xa1, b"alphachannel")
    other = section(0x82, b"?")
    long_rgb = section(0xaf, b"extended", True)
    for opts, keep in (("", rgb), ("texture=color", rgb), ("texture=alpha", alpha)):
        cases = []
        for name, first, second in (("rgb-first", rgb, alpha), ("alpha-first", alpha, rgb),
                                    ("rgb-second", other, rgb), ("alpha-second", other, alpha),
                                    ("both-rgb", rgb, rgb), ("both-alpha", alpha, alpha)):
            textures = first + second
            offset = 4 if first == keep else (4 + len(first) if second == keep else 0)
            cases.append(Case(name, section(0x7d, textures) + b"trailer",
                              keep if offset else None, offset=offset))
        for name, sample in (("empty", b""), ("partial", b"\0\0\1"), ("wrong-type", section(0x1c, rgb)),
                             ("short-parent", section(13, rgb)[:-1]), ("partial-extended-length", b"\0\0\0\x0d\xff"),
                             ("negative-extended-length", b"\0\0\0\x0d\x00\x00\x00\x80"),
                             ("bad-child", section(13, b"\x03\0\0\xaf12")),
                             ("short-second", section(13, other + b"\x04\0")),
                             ("no-matching-texture", section(13, other + other))):
            cases.append(Case(name, sample, None))
        # Only the packet bounds the children. The declared parent can be shorter.
        cases.append(Case("short-declaration", b"\x01\0\0\x0d" + rgb + alpha, keep,
                          offset=4 if keep == rgb else 4 + len(rgb)))
        cases.append(Case("unchecked-sibling", section(13, keep + b"\xff"), keep, offset=4))
        cases.append(Case("extended-child", section(13, long_rgb),
                          long_rgb[:-4] if keep == rgb else None, offset=4))
        extended_outer = section(13, b"abcde", True) + rgb
        cases.append(Case("extended-parent", extended_outer, rgb if keep == rgb else None, offset=13))
        yield "hapqa_extract", opts, "OK", cases
    yield "hapqa_extract", "texture=2", "ERANGE", []


def dif_block(kind, sta):
    return bytes([kind << 4 | 7, 0x24, 0x35, sta << 4 | 3]) + bytes(range(76))


def marker(y, v, u):
    block = bytearray(b"\xff" * 76)
    for value, flag, offsets in ((y, 6, (0, 10, 14, 20, 28, 30, 42)),
                                 (v, 22, (40, 50, 56)), (u, 22, (60, 66, 68))):
        for at in offsets:
            block[at:at+2] = bytes([value, flag])
    return bytes(block)


def dv_groups():
    matrix = [(kind, code) for kind in (9, 8, 10) for code in range(16)]
    for opts, mask, yvu in (("", 0xfffe, (98, 21, 128)), ("color=red:sta=ok", 1, (204, 127, 213)),
                            ("color=blue:sta=err", 0x8080, (157, 235, 127)),
                            ("color=white:sta=A+B", 0x1414, (127, 0, 0)),
                            ("color=black:sta=0", 0, (128, 0, 0)),
                            ("color=black:sta=65535", 65535, (128, 0, 0))):
        replacement = marker(*yvu)
        cases = []
        for name, blocks, tail in (("empty", [], b""), ("one-partial", [], dif_block(9, 7)[:-1]),
                                   ("one", [(9, 7)], b""), ("not-video", [(8, 7)], b""),
                                   ("all-status-values", matrix, dif_block(9, 15)[:79]),
                                   ("interleaved", [(8, 7), (9, 0), (9, 15), (8, 2), (9, 7)], b"tail")):
            raw, out = bytearray(), bytearray()
            matches = 0
            for kind, code in blocks:
                block = dif_block(kind, code)
                raw.extend(block)
                if kind == 9 and mask & (1 << code):
                    out.extend(block[:4] + replacement)
                    matches += 1
                else:
                    out.extend(block)
            cases.append(Case(name, bytes(raw) + tail, bytes(out) + tail, write=bool(matches)))
        yield "dv_error_marker", opts, "OK", cases


def client(build, binary, cc, archive=None):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    # Static FFmpeg archives retain their system and platform dependencies.
    libs = [arg for key in ("EXTRALIBS-avcodec", "EXTRALIBS-avutil")
            for arg in shlex.split(config[key]) if arg != "-lvive_picture_metadata"]
    subprocess.run([cc, "-std=c17", "-I", build, "-I", build / "src", HERE / "client.c",
                    build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *([archive] if archive else []), *libs, "-o", binary], check=True)


def observe(binary, name, options, cases, modes=MODES):
    input_text = "".join(f"{mode} {case.payload.hex()}\n" for case in cases for mode in modes)
    result = subprocess.run([binary, name, options], input=input_text, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"{binary} {name} {options}: {result.returncode}\n{result.stderr}")
    return result.stdout.splitlines()


def compare(binary, groups):
    counts = {}
    for name, options, init, cases in groups:
        traces = observe(binary, name, options, cases)
        expected = ["init " + init, *(case.expected(mode) for case in cases for mode in MODES)]
        if traces != expected:
            for index, (got, wanted) in enumerate(zip(traces, expected)):
                if got != wanted:
                    label = "init" if not index else (cases[(index-1)//len(MODES)].name, MODES[(index-1)%len(MODES)])
                    raise AssertionError((name, options, label, got[:260], wanted[:260]))
            raise AssertionError((name, options, len(traces), len(expected)))
        count = counts.setdefault(name, dict(option_sets=0, packets=0))
        count["option_sets"] += 1
        count["packets"] += len(cases) * len(MODES)
    return counts


def source_controls(build, core, root, cc, groups):
    # Use the same registered FFmpeg objects with three alternative checked roots.
    rules = (("prores.vive", "(transfer, 23)", "(transfer, 25)"),
             ("hapqa.vive", "wanted = 15", "wanted = 14"),
             ("dv.vive", "((sta >> code) & 1) != 0", "((sta >> code) & 1) == 0"))
    source = source_tree(root, HERE, [rule[0] for rule in rules] + ["packet.vive"])
    for name, old, new in rules:
        edit(source / name, old, new)
    provider = library(root / "link", core / ".lake/build/bin/nativeC", cc, core / "runtime", source)
    binary = root / "client"
    client(build, binary, cc, provider)
    changes = {}
    picks = (("prores_metadata", "color_trc=arib-std-b67", "minimum"),
             ("hapqa_extract", "texture=color", "rgb-first"), ("dv_error_marker", "", "one"))
    for name, options, label in picks:
        cases = next(cases for group, opt, _, cases in groups if (group, opt) == (name, options))
        case = next(case for case in cases if case.name == label)
        if name == "prores_metadata":
            changed = bytearray(case.payload)
            changed[25] = 18
            expected = Case(label, case.payload, bytes(changed), write=True)
        elif name == "hapqa_extract":
            expected = Case(label, case.payload, None)
        else:
            expected = Case(label, case.payload, case.payload)
        trace = observe(binary, name, options, [case], modes="s")
        assert trace == ["init OK", expected.expected("s")] and trace[1] != case.expected("s"), (name, trace)
        changes[name] = label
    return changes


def build_products(work, archive, core, cc):
    link = work / "link"
    provider = library(link, core / ".lake/build/bin/nativeC", cc, core / "runtime")
    flags = ["--cc=" + cc, "--disable-everything", "--disable-programs", "--disable-doc",
             "--disable-debug", "--disable-network", "--disable-autodetect", "--disable-avformat",
             "--disable-avfilter", "--disable-avdevice", "--disable-swscale", "--disable-swresample",
             "--enable-bsf=prores_metadata,hapqa_extract,dv_error_marker"]
    for mode in ("stock", "vive"):
        src, build = work / ("src-" + mode), work / mode
        build.mkdir(exist_ok=True)
        prepare(src, archive)
        options = list(flags)
        if mode == "vive":
            patch = HERE / "ffmpeg.patch"
            applied = subprocess.run(["git", "apply", "--check", "--reverse", patch],
                                     cwd=src, capture_output=True).returncode == 0
            if not applied:
                subprocess.run(["git", "apply", patch], cwd=src, check=True)
            options += ["--enable-version3", "--enable-libvive-picture-metadata",
                        "--extra-cflags=-I" + str(link), "--extra-ldflags=-L" + str(link)]
        subprocess.run([src / "configure", *options], cwd=build, check=True, stdout=sys.stderr)
        subprocess.run(["make", f"-j{os.cpu_count()}", "libavcodec/libavcodec.a", "libavutil/libavutil.a"],
                       cwd=build, check=True, stdout=sys.stderr)
    return work / "stock", work / "vive", provider


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--archive", type=Path, help="build from the pinned FFmpeg archive")
    for option in ("stock", "vive", "library"):
        parser.add_argument("--" + option, type=Path)
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.archive:
        stock, vive, provider = build_products(work, args.archive.resolve(), args.core.resolve(), args.cc)
    elif args.stock and args.vive and args.library:
        stock, vive, provider = args.stock.resolve(), args.vive.resolve(), args.library.resolve()
    else:
        parser.error("supply --archive or all of --stock, --vive and --library")
    groups = [*prores_groups(), *hap_groups(), *dv_groups()]
    summary = {}
    for mode, build in (("stock", stock), ("vive", vive)):
        binary = work / (mode + "-client")
        client(build, binary, args.cc, provider if mode == "vive" else None)
        summary[mode] = compare(binary, groups)
        for unit, roots in (("prores_metadata", PRORES), ("hapqa_extract", HAP), ("dv_error_marker", DV)):
            imports = subprocess.check_output(["nm", "-u", build / f"libavcodec/bsf/{unit}.o"], text=True)
            symbols = {line.split()[-1].lstrip("_") for line in imports.splitlines() if line.split()}
            assert ("vive_" + roots[0] in symbols) == (mode == "vive")
            if mode == "vive":
                assert all("vive_" + root in symbols for root in roots), (unit, symbols)
    with TemporaryDirectory(dir=work) as stage:
        summary["source_controls"] = source_controls(vive, args.core.resolve(), Path(stage), args.cc, groups)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
