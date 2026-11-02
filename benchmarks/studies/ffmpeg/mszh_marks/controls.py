"""Cross the identity-map fast path and original distance-specific FFmpeg treatments."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.studies.ffmpeg.board_marked.marks import call_counts, observe
from benchmarks.studies.ffmpeg.reservation_products.sdk import recipe


def link(sdk, out, avutil, provider):
    command = recipe(sdk, "ffmpeg_g", "libavutil/libavutil.a")
    command[command.index("-o") + 1] = out
    command[command.index("-lavutil")] = avutil
    subprocess.run([*command, provider], cwd=sdk, check=True)


def bulk_control(args, products, role, text, core):
    original = products / role
    dest = args.artifacts / ("remove-before" if role == "before" else "restore-after")
    dest.mkdir(exist_ok=True)
    unit, obj = dest / "backptr.c", dest / "backptr.o"
    unit.write_text(text)
    subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", unit, "-o", obj], check=True)
    archive = dest / "libvive_backptr.a"
    subprocess.run(["ar", "rcs", archive, obj], check=True)
    program = dest / "ffmpeg"
    link(args.stock_sdk, program, original / "libavutil.a", archive)
    return program


def distance_control(args, products, name, predicate):
    held = products / "before"
    dest = args.artifacts / name
    dest.mkdir(exist_ok=True)
    source = (held / "src/libavutil/mem.c").read_text()
    source = source.replace("#if !CONFIG_LIBVIVE_BACKPTR\nstatic void fill16", "static void fill16", 1)
    source = source.replace("}\n\n#endif\n\nvoid av_memcpy_backptr", "}\n\nvoid av_memcpy_backptr", 1)
    start = source.index("void av_memcpy_backptr(")
    branch = source.index("#if CONFIG_LIBVIVE_BACKPTR\n", start) + len("#if CONFIG_LIBVIVE_BACKPTR\n")
    stock_start = source.index("#else\n", branch) + len("#else\n")
    stock_end = source.index("#endif", stock_start)
    body = source[stock_start:stock_end]
    changed = dest / "mem.c"
    changed.write_text(source[:branch] + f"    if ({predicate}) {{\n" + body + "        return;\n    }\n" + source[branch:])
    upstream = (args.stock_sdk / "src").resolve()
    cmd = recipe(args.stock_sdk, "libavutil/mem.o", str(upstream / "libavutil/mem.c"))
    cmd[cmd.index("-o") + 1] = dest / "mem.o"
    for i, part in enumerate(cmd):
        if str(part).endswith("/mem.c"):
            cmd[i] = changed
        elif str(part).endswith("/mem.d"):
            cmd[i] = dest / "mem.d"
    cmd[1:1] = ["-I", held, "-I", upstream / "libavutil"]
    subprocess.run(cmd, cwd=args.stock_sdk, check=True)
    archive = dest / "libavutil.a"
    shutil.copyfile(held / "libavutil.a", archive)
    subprocess.run(["ar", "rcs", archive, dest / "mem.o"], check=True)
    binary = dest / "ffmpeg"
    link(args.stock_sdk, binary, archive, held / "libvive_backptr.a")
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--stock-sdk", type=Path, required=True)
    parser.add_argument("--before-core", type=Path, required=True)
    parser.add_argument("--after-core", type=Path, required=True)
    parser.add_argument("--artifacts", type=Path, required=True)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    args.artifacts = args.artifacts.resolve()
    args.stock_sdk = args.stock_sdk.resolve()
    args.artifacts.mkdir(parents=True, exist_ok=True)
    root = args.cache.resolve() / "mszh-marked/products"
    before = (root / "before/backptr.c").read_text()
    after = (root / "after/backptr.c").read_text()
    guarded = next(line for line in before.splitlines() if line.startswith("L8:") and "vv_copy_disjoint" in line)
    scalar = next(line for line in after.splitlines() if line.startswith("L8:") and "s6 < s3" in line)
    programs = {
        "remove-before": bulk_control(args, root, "before", before.replace(guarded, scalar), args.before_core),
        "restore-after": bulk_control(args, root, "after", after.replace(scalar, guarded), args.after_core),
    }
    for distance in (1, 2, 3, 4):
        name = "stock-distance-" + str(distance)
        programs[name] = distance_control(args, root, name, f"back == {distance}")
    programs["stock-larger"] = distance_control(args, root, "stock-larger", "back > 4")
    oracle = (root / "media/expected.bgr").read_bytes()
    rows = []
    for name, binary in programs.items():
        profile = binary.with_name("registered.cg")
        cmd = [binary, "-v", "error", "-threads", "1", "-i", root / "media/normal.avi", "-pix_fmt", "bgr24", "-f", "rawvideo", "-"]
        result = observe(cmd, profile, marker="av_memcpy_backptr", expected=oracle)
        rows.append(dict(role=name, calls=call_counts(profile, ("av_memcpy_backptr",))["av_memcpy_backptr"], **result))
    (args.artifacts / "report.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
