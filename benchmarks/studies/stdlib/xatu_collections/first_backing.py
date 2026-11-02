"""Replay the archived four/eight-slot capacity and cold/warmed procedure observations."""
import gzip
import json
import os
import re

from .build import ARCH
from .custody import emit
from .sources import HERE, ROOT, SOURCES

ORIGINAL = SOURCES / "defaults/first-backing"
MASK = (1 << 64) - 1


def digest(n, salt):
    h = 7
    for i in range(n): h = (h * 33 + (((i + salt) & MASK) ^ 90)) & MASK
    return h


def first_backing(build, out, profile):
    base = json.load(gzip.open(SOURCES / "defaults/four-eight.json.gz", "rt"))
    warm = json.load(gzip.open(ORIGINAL / "warm.json.gz", "rt"))
    saved = json.load(gzip.open(ORIGINAL / "units.json.gz", "rt"))
    h = build.host
    def compile(file, name, *, cpp=False, flags=()):
        obj = out / (name + ".o")
        h.run([h.cxx if cpp else h.cc, "-O3", *ARCH, "-std=c++20" if cpp else "-std=c11",
               *flags, "-c", file, "-o", obj])
        return obj
    def link(name, objects, *, role="cpp"):
        exe = out / name
        driver = h.cxx if role == "cpp" else h.cc
        libraries = ["-pthread", "-ldl", "-lm"] if role == "rust" else []
        h.run([driver, *objects, *libraries, "-o", exe])
        return exe
    source = build.tree("after", "eight")
    runtime = source.parent / "runtime"
    units = {}
    for role, text in saved.items():
        file = out / ("original-" + role + ".c")
        file.write_text(text)
        units["original-" + role] = (file, runtime)
    for label, native in build.natives.items():
        for variant in ("eager", "four", "eight"):
            checked = build.tree(label, variant) / "hash-storage/empty_map.vive"
            file = out / (label + "-" + variant + ".c")
            file.write_text(emit(native, checked, "map_series", "vive_map_series"))
            units[label + "-" + variant] = (file, native.runtime)
    bodies, counts = {}, {}
    counting = compile(ORIGINAL / "driver.c", "counting", flags=["-Dvive_empty_map_region=vive_map_series"])
    for role, (file, header) in units.items():
        bodies[role] = compile(file, role, flags=["-I", header])
        count = compile(file, role + "-count", flags=["-I", header, "-include", ORIGINAL / "alloc.h"])
        counts[role] = link(role + "-counts", [counting, count])
    bodies["cpp"] = compile(ORIGINAL / "series.cc", "cpp-map", cpp=True)
    counts["cpp"] = link("cpp-counts", [counting, bodies["cpp"], compile(ORIGINAL / "new.cc", "cpp-new", cpp=True)])
    bodies["rust"] = build.hash_rust()
    observer = compile(HERE / "observe.c", "glibc", flags=["-D_GNU_SOURCE", "-I", ROOT / "core/bench/owned-vector"])
    counts["rust"] = link("rust-counts", [compile(HERE / "first_glibc.c", "rust-count"), observer, bodies["rust"]])
    marks = compile(HERE / "first_glibc.c", "unused-rust-export-marks", flags=["-DONLY_MARKS"])
    selected = [r for r in base["allocations"] if r["role"] == "stock"]
    tape = "".join(f"{r['n']} {r['salt']} {r['reserve']} -1\n" for r in selected)
    old_alloc = {(r["role"], r["n"], r["salt"], r["reserve"]): r for r in base["allocations"]}
    resource, profiles = [], []
    for role, binary in counts.items():
        raw = h.run([binary], input=tape).stdout.splitlines()
        for frame, line in zip(selected, raw, strict=True):
            n, salt, reserve = (frame[k] for k in ("n", "salt", "reserve"))
            ok, result, acquire, requested, free = map(int, line.split())
            if not ok or result != digest(n, salt) or acquire != free: raise RuntimeError(f"{role}: failed {frame}")
            orig = "stock" if role == "cpp" else role.removeprefix("original-")
            old = old_alloc.get((orig, n, salt, reserve))
            resource.append(dict(role=role, n=n, salt=salt, reserve=reserve, acquisitions=acquire,
                                 requested_bytes=requested, frees=free, digest=result,
                                 original_equal=None if old is None else (acquire, requested) == (old["allocations"], old["requested_bytes"])))
    originals = {(stage, r["role"], r["n"]): r["Ir"] for stage, data in
                 (("first", base["whole_lifetime_instructions"]), ("warm", warm["rows"])) for r in data}
    selected_sizes = (0, 1, 3, 4, 6, 7, 12, 17, 64) if profile == "original" else (0, 1, 4, 64)
    env = os.environ | {"LD_BIND_NOW": "1"}
    for role, body in bodies.items():
        is_rust = role == "rust"
        flags = ["-Dvive_map_series=rust_map_series"] if is_rust else []
        for stage, driver in (("first", "series_driver.c"), ("warm", "series_warm_driver.c")):
            host = compile(ORIGINAL / driver, role + "-" + stage + "-driver", flags=flags)
            exe = link(role + "-" + stage, [host, body, *([marks] if is_rust else [])], role=role)
            symbol = "xatu_series_measured" if stage == "warm" else ("rust_map_series" if is_rust else "vive_map_series")
            for n in selected_sizes:
                cg = out / f"{role}-{stage}-{n}.cg"
                cmd = [build.args.valgrind, "--tool=callgrind", "--quiet", "--collect-atstart=no",
                       "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(cg), exe, n, 5, 0, 2]
                if int(h.run(cmd, env=env).stdout) != digest(n, 5): raise RuntimeError("Wrong marked map result")
                ir = int(re.search(r"^totals: (\d+)", cg.read_text(), re.M)[1]) / 2
                orig = "stock" if role == "cpp" else role.removeprefix("original-")
                archived = originals.get((stage, orig, n))
                profiles.append(dict(role=role, n=n, stage=stage, marked_calls=2, instructions_per_call=ir,
                                     archived_instructions=archived, original_equal=None if archived is None else ir == archived))
    return dict(original_allocation_rows=len(base["allocations"]), original_first_ir=len(base["whole_lifetime_instructions"]),
                original_warm_ir=len(warm["rows"]), allocation_observations=resource, marked_profiles=profiles)
