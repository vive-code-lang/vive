"""Replay a primitive measurement with the original native operation or counter."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.runtime.common import HISTORY, Native, history


def md5_allocations(build):
    original = history("md5_allocation_study", "md5/check.py")
    source = build.entry("md5", HISTORY.parent / "std/md5.vive")
    library = original.native_md5(build.bins / "nativeC", build.cc, build.out,
                                  source=source, runtime=build.runtime)
    stream = original.Stream(library)
    rows = []
    for size in (0, 55, 56, 64, 65, 192):
        data = bytes((i*31+7) & 255 for i in range(size))
        for cut in dict.fromkeys((0, min(size, 17))):
            digest = stream.digest([data[:cut], data[cut:]])
            if digest != hashlib.md5(data).hexdigest():
                raise ValueError(f"incorrect digest for {size} bytes split at {cut}")
            rows.append({"bytes": size, "split_at": cut, "digest": digest, "owned_allocations": 0})
    return rows


def utf8_instructions(build, check_only):
    directory = HISTORY / "utf8"
    flags = ["-march=x86-64-v3"] if platform.machine() == "x86_64" else []
    rust_flags = ["-Ctarget-cpu=x86-64-v3"] if flags else []
    main = build.object(directory / "cost-driver.c", "driver", flags=flags)
    units = [build.object(build.export(op, directory / "client.vive", op), op, flags=flags)
             for op in ("scan", "owned")]
    programs = {"vive": build.link("vive", [main, *units]),
                "cpp": build.link("icu", [main, build.object(directory / "cost.cpp", "icu",
                                                             cpp=True, flags=flags)], cpp=True),
                "rust": build.link("rust", [main, build.rust_library(directory / "cost.rs", "stock", rust_flags)])}
    rows = []
    for shape, motif in ((0, b"A"), (2, "A¢B🙂星éCDE".encode())):
        data = motif * (256 // len(motif))
        for owned, op in enumerate(("scan", "owned")):
            expected = 33 + (4*len(data)+1 if owned else 8*len(data))
            if owned:
                for byte in bytes([0xa5]) + data:
                    expected = (expected*33 + byte) & (2**64-1)
            for arm, executable in programs.items():
                argv = [executable, "256", str(shape), "1", str(owned)]
                profile = build.out / f"{op}-{shape}-{arm}.callgrind"
                if not check_only:
                    argv = ["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                            "--toggle-collect=vive_"+op, "--callgrind-out-file="+str(profile), *argv]
                observed = int(build.run(argv).stdout.strip())
                if observed != expected:
                    raise ValueError(f"{arm} {op} produced {observed}, expected {expected}")
                row = {"arm": arm, "operation": op, "shape": "mixed" if shape else "ascii",
                       "bytes": 256, "digest": observed}
                if not check_only:
                    match = re.search(r"^totals:\s+(\d+)\s*$", profile.read_text(), re.M)
                    if not match or int(match[1]) == 0:
                        raise ValueError(f"no collected guest instructions in {profile}")
                    row["guest_instructions"] = int(match[1])
                rows.append(row)
    return rows


def packed_allocations(build, family):
    if not sys.platform.startswith("linux") or platform.machine() != "x86_64":
        raise SystemExit("The historical packed-key allocator observer requires x86-64 Linux and GNU ld.")
    directory = HISTORY / family
    sys.path.insert(0, str(directory))
    original = history("packed_allocation_study", family+"/measure.py")
    original.CORE = build.core
    run = original.run

    def compile_command(*argv, **kwargs):
        if len(argv) > 2 and argv[1] == "export":
            argv = [argv[0], argv[1], build.entry(str(argv[4]), Path(argv[2])), *argv[3:]]
        return run(*argv, **kwargs)

    original.run = compile_command
    os.environ.update(CC=build.cc, CXX=build.cxx, RUSTC=build.rust)
    original.build(build.out)
    pairs = family == "packed-bytes"
    kinds = ("packed_pairs", "prefix_map") if pairs else ("packed_map", "packed_set")
    arms = ("vive", "cpp", "rust") if pairs else ("vive", "copying", "cpp", "rust")
    rows = []
    for kind in kinds:
        for mode in (0, 3):
            for arm in arms:
                _, trace = original.invoke(build.out, kind, 128, mode, arm, audit=True, oracle=original.digest)
                mallocs, callocs, initial, frees, resizes, size16 = map(int, trace.split())
                if mallocs+callocs+initial != frees:
                    raise ValueError(f"unbalanced allocation trace for {kind}/{arm}: {trace}")
                rows.append({"kernel": kind, "arm": arm, "keys": 128, "mode": mode,
                             "digest": original.digest(kind, 128, mode), "allocations": mallocs+callocs+initial,
                             "frees": frees, "resizes": resizes, "size16": size16})
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", choices=("md5", "utf8", "packed-bytes", "packed-lookup"))
    cli.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    cli.add_argument("--out", type=Path, help="retain generated objects and counter profiles")
    cli.add_argument("--cc", default=os.getenv("CC", "clang"))
    cli.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    cli.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    cli.add_argument("--check-only", action="store_true", help="verify UTF-8 controls without Callgrind")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-primitive-study-") as tmp:
        out = args.out or Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        build = Native(args.core, out, args)
        if args.study == "md5":
            rows = md5_allocations(build)
        elif args.study == "utf8":
            rows = utf8_instructions(build, args.check_only)
        else:
            rows = packed_allocations(build, args.study)
        print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
