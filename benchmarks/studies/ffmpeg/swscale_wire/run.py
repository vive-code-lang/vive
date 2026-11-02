"""Compare complete monochrome FFmpeg and checked resize frames under the selected CPU dispatch."""
import argparse
import json
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = ROOT / "ports/ffmpeg/swscale"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(HERE))
from benchmarks.studies.stdlib.public_core import git_files, value_compiler
from geometry_check import FILTERS, resize_stock
import geometry_native
from lanes import measure as measure_lanes

REVISIONS = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
             "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
FILLS = [(-1, -1), (-1, -1), (0, 0), (0, 179), (165, 90), (90, 165), (255, 255)]


def products(args, role, work):
    revision = REVISIONS[role]
    core = value_compiler(args.repo, revision, args.cache, args.lake, getattr(args, role + "_core"), ("nativeC",))
    sources = args.cache / role / "source"
    port = sources / "ports/ffmpeg/swscale"
    if not (port / "resize.vive").is_file():
        git_files(args.repo, revision, ["ports/ffmpeg/swscale", "core/std"], sources)
    work.mkdir(parents=True, exist_ok=True)
    native = geometry_native.build_caller(core / ".lake/build/bin/nativeC", args.stock_build, work, False,
                                          candidate=port)
    sdk = args.stock_build
    scalar_init = work / "scalar.c"
    scalar_init.write_text('#include "libavutil/cpu.h"\n'
                           '__attribute__((constructor)) static void select_scalar(void) { av_force_cpu_flags(0); }\n')
    (work / "geometry_native.inc").symlink_to(PORT / "geometry_native.c")
    binaries = {"native": native}
    for name, units in (("probe", [HERE / "probe.c"]), ("scalar", [PORT / "geometry_native.c", scalar_init])):
        command = geometry_native.client_link(sdk)
        offset = command.index("ffprobe_g")
        program = work / name
        command[offset:offset + 1] = [program, "-std=c11", "-O3", "-I", PORT, "-I", work, "-I", core / "runtime",
                                      "-I", sdk, "-I", (sdk / "src").resolve(), *units,
                                      work / "vive_sws_resize.c", work / "vive_sws_row_bytes.c"]
        subprocess.run(command, cwd=sdk, check=True)
        binaries[name] = program
    return binaries


def visible(wire, width):
    stride = (width + 7) // 8
    return tuple((wire[y * stride + x // 8] >> (7 - x % 8)) & 1 for y in range(9) for x in range(width))


def frames(args, root):
    scalar_ffmpeg = root / "ffmpeg-scalar"
    scalar_ffmpeg.write_text("#!/bin/sh\nexec " + shlex.quote(str(args.ffmpeg)) + ' -cpuflags 0 "$@"\n')
    scalar_ffmpeg.chmod(0o755)
    observations, registered, intervention = [], [], []
    for role in args.roles:
        work = root / role
        programs = products(args, role, work)
        for fmt in ((0, 1) if args.full else (0,)):
            pixel = ("monow", "monob")[fmt]
            source = random.Random(3 + 32 * 7919 + 11 * 17 + fmt).randbytes(44)
            inp = work / (pixel + ".input")
            inp.write_bytes(source)
            for width in ((16, 17, 24) if args.full else (17,)):
                for scalar, cli in ((False, args.ffmpeg), (True, scalar_ffmpeg)):
                    name = f"{pixel}-{width}-{'scalar' if scalar else 'native'}"
                    gold = resize_stock(cli, source, fmt, (32, 11, width, 9), FILTERS[0])
                    oracle = work / (name + ".oracle")
                    oracle.write_bytes(gold)
                    for index, (src_fill, dst_fill) in enumerate(FILLS if args.full else [(0, 179)]):
                        stock, checked = [work / f"{name}-{index}.{actor}" for actor in ("stock", "checked")]
                        cmd = [programs["probe"], inp, stock, checked, width, src_fill, dst_fill, int(scalar), fmt]
                        region = list(map(int, subprocess.check_output(list(map(str, cmd)), text=True).split()))
                        actual, expected = checked.read_bytes(), stock.read_bytes()
                        if not (len(gold) == len(expected) == len(actual) == 9 * ((width + 7) // 8)):
                            raise ValueError((role, name, "wire length"))
                        observations.append(dict(role=role, format=pixel, width=width, forced_scalar=scalar,
                            source_fill=src_fill, destination_fill=dst_fill, repeat=index, region=region,
                            input_hex=source.hex(), stock_cli=gold.hex(), stock_api=expected.hex(), checked=actual.hex(),
                            pixels=width * 9, api_cli_wire_equal=gold == expected, checked_api_wire_equal=actual == expected,
                            checked_api_visible_differences=sum(a != b for a,b in zip(visible(actual,width),visible(expected,width))),
                            checked_cli_visible_differences=sum(a != b for a,b in zip(visible(actual,width),visible(gold,width))),
                            wire_differences=[(i,a,b) for i,(a,b) in enumerate(zip(expected,actual)) if a != b]))
                    if width == 17:
                        dispatch = "scalar" if scalar else "native"
                        cmd = [programs[dispatch], str(fmt), "0", "32", "11", "17", "9", inp, oracle]
                        check = subprocess.run(cmd, capture_output=True, text=True)
                        clocks = []
                        if check.returncode == 0:
                            output = subprocess.check_output([*cmd, "8", "6"], text=True)
                            clocks = [line.split() for line in output.splitlines() if len(line.split()) == 5]
                            if len(clocks) != 18 or any(int(line[-1]) <= 0 for line in clocks):
                                raise ValueError((role, name, "incomplete registered clock"))
                        registered.append(dict(role=role, dispatch=dispatch, format=pixel, admitted=check.returncode==0,
                                               returncode=check.returncode, elapsed_rows=clocks))
            if args.lanes and role == "after" and fmt == 0:
                intervention = measure_lanes(programs["probe"], inp, work / "lanes")
    return dict(observations=observations, registered=registered, intervention=intervention)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-swscale-wire")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--lake", default="lake")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--ffmpeg", type=Path, required=True)
    p.add_argument("--roles", nargs="+", choices=REVISIONS, default=["after"])
    p.add_argument("--full", action="store_true")
    p.add_argument("--lanes", action="store_true", help="change one unused luma lane in the unstripped x86-64 FFmpeg packer with GDB")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    args.stock_build = args.stock_build.absolute()
    args.ffmpeg = args.ffmpeg.absolute()
    with tempfile.TemporaryDirectory(prefix="vive-swscale-wire-") as tmp:
        report = frames(args, Path(tmp))
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
