"""Count actual checked hash probes and observe glibc across vector-of-map disposal."""
from pathlib import Path
import argparse
import gzip
import json
import os
import platform
import re
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.xatu_collections.build import ARCH, Build
from benchmarks.studies.stdlib.xatu_collections.custody import emit
from benchmarks.studies.stdlib.xatu_collections.first_backing import first_backing
from benchmarks.studies.stdlib.xatu_collections.sources import SOURCES

SOURCE = SOURCES / "phases"
KEYS = {"consecutive": (0, "return x;"), "low-eight-zero": (1, "return x<<8;"),
        "mixed-word": (2, "x^=x>>30; x*=UINT64_C(13787848793156543929); x^=x>>27; "
                          "x*=UINT64_C(10723151780598845931); return x^(x>>31);")}


def instrument_find(code):
    sites = {
        "L0: (*a4) = a3 & a1;": "L0: probe_begin(a1+1); (*a4) = a3 & a1;",
        "L0: if (!(vv_slots_has(&(*(*a0)), (*a3))))": "L0: probe_touch(); if (!(vv_slots_has(&(*(*a0)), (*a3))))",
        "extern bool map_phase_mark(uint64_t);": "extern bool map_phase_mark(uint64_t);\n"
            "extern void probe_begin(uint64_t); extern void probe_touch(void); extern void probe_end(void);",
    }
    for a, b in sites.items():
        if code.count(a) != 1: raise RuntimeError("The checked find has no unique original probe site: " + a)
        code = code.replace(a, b)
    start = code.index("L0: probe_begin(a1+1);")
    old = "L11: return true;\nL12: return false;"
    end = code.index(old, start)
    return code[:end] + code[end:].replace(old, "L11: probe_end(); return true;\nL12: probe_end(); return false;", 1)


def geometry(build, out):
    original = [json.loads(l) for l in gzip.open(SOURCE / "geometry.jsonl.gz", "rt")]
    results = []
    for shape, (profile, key) in KEYS.items():
        observer = build.cc(SOURCE / "probe_histogram.c", "geometry_driver_" + shape, flags=[f"-DPROFILE={profile}"])
        cpp = out / (shape + ".cpp")
        cpp.write_text((SOURCE / "geometry.cpp").read_text().replace("static Word make_key(Word x){return x;}",
                                                                     "static Word make_key(Word x){" + key + "}"))
        objects = {"cpp": build.cc(cpp, "cpp_" + shape, cpp=True)}
        for label, n in build.natives.items():
            checked = build.tree(label, "eight") / "hash-storage/region" / (shape + ".vive")
            unit = out / (label + "-" + shape + ".c")
            unit.write_text(instrument_find(emit(n, checked, "map_phases", "vive_map_phases", granted=True)))
            objects[label] = n.object(unit, "find_" + shape, flags=ARCH)
        for role, obj in objects.items():
            exe = out / (role + "-" + shape)
            build.host.run([build.args.cxx, observer, obj, "-o", exe])
            old_role = "cpp" if role == "cpp" else "vive"
            for r in original:
                if r["distribution"] != shape or r["role"] != old_role: continue
                line = build.host.run([exe, r["entries"], r["batch"], r["salt"], r["reserve"]]).stdout
                cap, count, probes, maximum, digest, *hist = map(int, line.split())
                assert sum(hist) == count and sum((i + 1) * n for i, n in enumerate(hist)) == probes
                if digest != r["digest"]: raise RuntimeError("The original full lookup digest changed")
                matches = (cap, count, probes, maximum, hist) == (r["capacity"], r["queries"], r["probes"],
                                                                  r["max_probe"], r["histogram"])
                results.append(dict(issuer=role, distribution=shape, entries=r["entries"], batch=r["batch"],
                                    salt=r["salt"], reserve=r["reserve"], capacity=cap, queries=count, probes=probes,
                                    max_probe=maximum, histogram=hist, digest=digest, matches_original=matches))
    return dict(original_rows=len(original), observations=results)


def disposal(build, out, profile):
    driver = build.cc(SOURCE / "allocator_phases.c", "allocator_phases")
    snapshots, syscalls = [], []
    for label, n in build.natives.items():
        for mode in ("implicit", "vector-drop", "clear-release"):
            checked = build.tree(label, "eight") / "hash-storage/region" / ("vector-" + mode + ".vive")
            unit = out / (label + "-" + mode + ".c")
            unit.write_text(emit(n, checked, "map_phases", "vive_map_phases", granted=True))
            obj = n.object(unit, "vector_" + mode, flags=ARCH)
            exe = out / (label + "-" + mode)
            build.host.run([build.args.cc, driver, obj, "-o", exe])
            for batch in ((1, 16, 64, 128) if profile == "original" else (64,)):
                for reserve in (0, 64):
                    for disabled in (0, 1):
                        text = build.host.run([exe, 64, batch, reserve, 3, disabled, 0]).stdout
                        lines = [list(map(int, l.split())) for l in text.splitlines()]
                        assert len(lines) == 9
                        for k, phase, arena, used, free, top, brk, minor, major, digest in lines:
                            snapshots.append(dict(issuer=label, mode=mode, batch=batch, reserve=reserve,
                                                  trim_disabled=bool(disabled), history=k, phase=phase,
                                                  arena_delta=arena, used_delta=used, available_delta=free,
                                                  top_delta=top, program_break_delta=brk, minor=minor, major=major,
                                                  digest=digest))
                    if batch == 64:
                        for disabled in (0, 1):
                            path = out / f"{label}-{mode}-{reserve}-{disabled}.strace"
                            build.host.run(["strace", "-qq", "-e", "trace=brk,mmap,munmap,mremap,madvise,write",
                                            "-o", path, exe, 64, batch, reserve, 1, disabled, 1])
                            region = path.read_text().split('write(2, "EDGE 5', 1)[1].split('write(2, "EDGE 6', 1)[0]
                            calls = re.findall(r"^(brk|mmap|munmap|mremap|madvise)\(", region, re.M)
                            syscalls.append(dict(issuer=label, mode=mode, reserve=reserve, trim_disabled=bool(disabled),
                                                 calls=calls, brk_calls=calls.count("brk")))
    return dict(allocator_snapshots=snapshots, disposal_syscalls=syscalls)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("family", choices=("geometry", "disposal", "first-backing"))
    cli.add_argument("--before-core", type=Path, default=os.getenv("VIVE_BENCH_BEFORE_CORE"))
    cli.add_argument("--after-core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    cli.add_argument("--cc", default=os.getenv("CC", "clang"))
    cli.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    cli.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    cli.add_argument("--valgrind", default="valgrind")
    cli.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    cli.add_argument("--out", type=Path)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--cpu", type=int)
    args = cli.parse_args()
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vive-hash-resource-") as scratch:
        out = (args.out or Path(scratch)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        b = Build(args, out)
        if args.family == "geometry": result = geometry(b, out)
        elif args.family == "disposal": result = disposal(b, out, args.profile)
        else: result = first_backing(b, out, args.profile)
    result.update(family=args.family, profile=args.profile, platform=platform.platform(),
                  elapsed_seconds=time.monotonic() - start)
    body = json.dumps(result, separators=(",", ":")) + "\n"
    if args.output: args.output.write_text(body)
    else: print(body, end="")


if __name__ == "__main__":
    main()
