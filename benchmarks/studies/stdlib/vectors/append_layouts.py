"""Compare packed and contiguous 64 KiB string append against Clang++ std::string in two link orders."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import resource
import runpy
import shutil
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TEXT = Path("core/bench/utf8-mutate/measure.vive")
PROTOTYPE = "954e6dd4385406fb07db3731112440daedaed152"
PUBLIC = "a669c13cd3f194e639160a49062ad2ca8da028de"
PACKED = "73d7c7866cda17c6a4c84af748979d60a3bb2de3"
PACKED_PARENT = "258b54e5582e51937dae4a675499870df4ccbc9f"
PACKED_MODULE = Path("core/std/byte_vector.vive")
SUBJECTS = {
    "packed-parent": (PACKED_PARENT, TEXT),
    "packed": (PACKED, TEXT),
    "OctetText": (PROTOTYPE, Path("core/bench/owned-octets/measure.vive")),
    "Utf8String-octets": (PUBLIC, TEXT),
}
LAYOUTS = ("clock-first", "kernel-first")


def run(argv, **kwargs):
    result = subprocess.run(list(map(str, argv)), text=True, capture_output=True, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{result.stderr or result.stdout}")
    return result


def gcc_library(provider):
    if platform.system() != "Darwin":
        return ["-stdlib=libstdc++"], ["-stdlib=libstdc++"]
    if not provider:
        provider = next((p for v in range(17, 11, -1) if (p := shutil.which(f"g++-{v}"))), None)
    if not provider:
        raise ValueError("Clang++ needs GNU libstdc++ to reproduce the original public capacities. Pass --gnu-cxx with its g++ driver.")
    listing = run([provider, "-E", "-x", "c++", "-", "-v"], input="").stderr
    includes = [Path(line.strip()).resolve() for line in listing.splitlines()
                if line.startswith(" ") and "/include/c++/" in line]
    library = Path(run([provider, "-print-file-name=libstdc++.dylib"]).stdout.strip()).resolve()
    flags = ["-nostdinc++", *[value for path in includes for value in ("-isystem", path)]]
    return flags, ["-nostdlib++", library]


def marker_offsets(exe):
    symbols = {}
    for line in run(["nm", "-n", exe]).stdout.splitlines():
        fields = line.split()
        if len(fields) == 3:
            name = fields[2].removeprefix("_")
            if name in ("text_meter", "vive_mutation"):
                symbols[name] = int(fields[0], 16)
    return symbols["vive_mutation"]-symbols["text_meter"]


def child_cpu_ns():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e9*(usage.ru_utime+usage.ru_stime))


def packed_source(freeze, directory):
    source = freeze(ROOT, PACKED_PARENT, TEXT, directory)
    module = directory / PACKED_MODULE
    # Apply the single original Git change to its exact public parent before
    # selecting the storage spelling understood by the requested issuer.
    module.write_text(run(["git", "-C", ROOT, "show", f"{PACKED_PARENT}:{PACKED_MODULE}"]).stdout)
    run(["git", "apply", HERE / "packed-append.patch"], cwd=directory,
        env={**os.environ, "GIT_CEILING_DIRECTORIES": str(directory.parent)})
    module.write_text("".join(line for line in module.read_text().splitlines(keepends=True)
                              if line.strip() != "import storage"))
    return source


def build_programs(build, freeze, gnu_cxx, subjects):
    version = run([build.cxx, "--version"]).stdout.splitlines()[0]
    if "clang" not in version.lower():
        raise ValueError("Set CXX to Clang++ for the historical std::string control.")
    cxx_flags, link_flags = gcc_library(gnu_cxx)
    macros = run([build.cxx, *cxx_flags, "-dM", "-E", "-x", "c++", "-include", "bits/c++config.h", "-"], input="").stdout
    stdlib = {name: int(re.search(r"^#define "+name+r" (\d+)$", macros, re.M)[1])
              for name in ("__GLIBCXX__", "_GLIBCXX_RELEASE")}
    caller = build.object(HERE / "append_driver.c", build.out / "driver.o")
    bodies = {}
    for arm, (revision, entry) in subjects.items():
        source = packed_source(freeze, build.out / arm) if arm == "packed" else freeze(ROOT, revision, entry, build.out / arm)
        bodies[arm] = build.export(source, "measure_mutation", "vive_mutation")
    bodies["clang-string"] = build.object(HERE / "append_string.cpp", build.out / "string.o", cxx_flags, cpp=True)
    programs, offsets = {}, {}
    for arm, body in bodies.items():
        offsets[arm] = {}
        for layout in LAYOUTS:
            objects = [caller, build.meter, body] if layout == "clock-first" else [body, build.meter, caller]
            exe = build.out / f"{arm}-{layout}"
            run([build.cxx, *objects, *link_flags, "-lm", "-ldl", "-pthread", "-o", exe])
            programs[arm, layout] = exe
            offsets[arm][layout] = marker_offsets(exe)
        if not offsets[arm]["clock-first"] > 0 > offsets[arm]["kernel-first"]:
            raise ValueError(f"{arm} linker placed the kernel and clock in the same order: {offsets[arm]}")
    return programs, offsets, version, stdlib


def main():
    registry = json.loads((ROOT / "benchmarks/coverage/vectors.json").read_text())
    marked = next(row for row in registry if row.get("id") == "vectors-octet-append-region")
    receiver = ROOT / marked["replay"]["argv"][1]
    common = runpy.run_path(str(receiver))
    freeze = runpy.run_path(str(receiver.with_name("octet_regions.py")))["checked_sources"]
    cli = argparse.ArgumentParser(description=__doc__,
        epilog="Use original [STAGE] to replay its frozen issuer and the original 211-byte padded placement.")
    cli.add_argument("--core", type=Path, default=common["installed_core"](), help="Core checkout with nativeC built")
    cli.add_argument("--out", type=Path, help="keep both link layouts and the JSON report")
    cli.add_argument("--check-only", action="store_true", help="verify both link orders with clocks disabled")
    cli.add_argument("--rounds", type=int, default=8, help="counterbalanced blocks per shape and layout")
    cli.add_argument("--calls", type=int, default=16, help="fresh source/destination owners per process")
    cli.add_argument("--x86-64-v3", action="store_true", help="select the original compatible x86 target")
    cli.add_argument("--gnu-cxx", default=os.environ.get("GNU_CXX"), help="GNU C++ driver providing libstdc++ on macOS")
    cli.add_argument("--cpu", type=int, help="pin the runner and its children to a Linux CPU")
    cli.add_argument("--subject", action="append", choices=SUBJECTS,
                     help="compare only the selected Vive stage with the Clang++ string control")
    args = cli.parse_args()
    args.instructions, args.study = False, "append-layouts"
    if args.calls < 1 or args.rounds < 1:
        cli.error("--calls and --rounds must be positive")
    if args.x86_64_v3 and platform.machine().lower() not in ("x86_64", "amd64"):
        cli.error("--x86-64-v3 requires compatible x86-64 hardware")
    if args.cpu is not None:
        if not hasattr(os, "sched_setaffinity"):
            cli.error("--cpu needs Linux processor affinity")
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-append-layouts-") as scratch:
        out = args.out.resolve() if args.out else Path(scratch)
        out.mkdir(parents=True, exist_ok=True)
        build = common["Build"](out, args)
        subjects = {name: SUBJECTS[name] for name in args.subject or SUBJECTS}
        programs, offsets, clang, stdlib = build_programs(build, freeze, args.gnu_cxx, subjects)
        rows = []
        arms = [*subjects, "clang-string"]
        calls = 1 if args.check_only else args.calls
        for shifted in (0, 1):
            for grow in (0, 1):
                name = ("shifted" if shifted else "aligned")+"-"+("grow" if grow else "reserved")
                expected, samples = None, []
                for block in range(1 if args.check_only else args.rounds):
                    rotation = (block//2)%len(arms)
                    order = arms[rotation:]+arms[:rotation]
                    if block%2:
                        order.reverse()
                    for layout in (LAYOUTS if block%2 == 0 else LAYOUTS[::-1]):
                        for arm in order:
                            if not args.check_only:
                                started, cpu_start = time.perf_counter_ns(), child_cpu_ns()
                            proc = run([programs[arm, layout], shifted, grow, calls])
                            if not args.check_only:
                                wall, cpu = time.perf_counter_ns()-started, child_cpu_ns()-cpu_start
                            count, length, capacity, digest = map(int, proc.stdout.split())
                            marker = re.search(r"^vector-region (\d+) (\d+) (\d+)$", proc.stderr, re.M)
                            assert count == calls and marker and tuple(map(int, marker.groups()[:2])) == (calls, calls)
                            frame = (length, capacity, digest)
                            if expected is None:
                                expected = frame
                            assert frame == expected, (name, arm, layout, frame, expected)
                            sample = dict(block=block, layout=layout, arm=arm, calls=calls)
                            if not args.check_only:
                                sample["marked_ns"] = int(marker[3])
                                assert sample["marked_ns"] > 0, (name, arm, layout)
                                sample["ns_per_append"] = int(marker[3])/calls
                                sample["process_wall_ns"], sample["process_cpu_ns"] = wall, cpu
                            samples.append(sample)
                rows.append(dict(case=name, length=expected[0], capacity=expected[1], digest=expected[2], samples=samples))
        stamp = build.core.parent / "revision"
        issuer = stamp.read_text().strip() if stamp.is_file() else run(["git", "-C", build.core, "rev-parse", "HEAD"]).stdout.strip()
        report = dict(mode="check" if args.check_only else "elapsed", machine=platform.machine(),
                      source_revision=run(["git", "-C", ROOT, "rev-parse", "HEAD"]).stdout.strip(),
                      source_dirty=bool(run(["git", "-C", ROOT, "status", "--porcelain", "--",
                                             HERE.relative_to(ROOT), receiver.parent.relative_to(ROOT),
                                             "benchmarks/coverage/vectors.json"]).stdout),
                      issuer=issuer,
                      subjects={arm:f"{revision}:{entry}" for arm,(revision,entry) in subjects.items()},
                      packed_parent=PACKED_PARENT, packed_patch=str((HERE / "packed-append.patch").relative_to(ROOT)),
                      clang=clang, libstdcxx=stdlib, cpu=args.cpu,
                      target="x86-64-v3" if args.x86_64_v3 else "toolchain default",
                      kernel_minus_clock_bytes=offsets, rows=rows)
        result = json.dumps(report, indent=2)+"\n"
        print(result, end="")
        if args.out:
            (out / "report.json").write_text(result)


if __name__ == "__main__":
    if sys.argv[1:2] == ["original"]:
        del sys.argv[1]
        runpy.run_path(str(HERE / "append_history/run.py"), run_name="__main__")
    else:
        main()
