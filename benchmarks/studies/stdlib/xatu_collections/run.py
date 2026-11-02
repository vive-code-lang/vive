"""Replay a bounded Xatu collection experiment with explicit time and ownership windows."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json
import os
import platform
import random
import re
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.xatu_collections.build import Build, SHAPES
from benchmarks.studies.stdlib.xatu_collections.custody import first_owners, packed_owners, removal_owners
from benchmarks.studies.stdlib.xatu_collections.sources import HERE, BASE, PACKED_BASE, RECORD_INITIAL, SOURCES

MASK = (1 << 64) - 1
ALLOC_FIELDS = ("acquisitions", "frees", "resizes", "requested_bytes", "live_requested_delta",
                "arena_delta", "used_delta", "top_delta", "program_break_delta", "minor_faults")


@dataclass(frozen=True)
class Case:
    name: str
    n: int
    a: int
    b: int
    c: int
    region: int
    repeats: int


def cases(family, profile):
    if family in ("map", "set"):
        return [Case(f"default-{n}", n, 0, 0, 0, 0, repeats)
                for n, repeats in ((0, 65536), (1, 16384), (4, 4096), (64, 256))]
    if family == "phases":
        return [Case(f"{name}-{'reserved' if reserve else 'grow'}-{stage}", 64, 64, shape, reserve, region, 12)
                for shape, name in enumerate(SHAPES) for reserve in (0, 64)
                for region, stage in enumerate(("lifecycle", "insert", "lookup", "destroy"))
                if region or (shape == 0 and not reserve)]
    if family == "removal":
        sizes = (16, 128) if profile == "original" else (128,)
        return [Case(f"{n}-{'long' if mode & 2 else 'short'}-{'mixed' if mode & 1 else 'hits'}",
                     n, mode, 0, 0, 1, 64 if n == 128 else 256) for n in sizes for mode in range(4)
                if n == 128 or mode in (0, 3)]
    if family == "packed":
        n = 65536 if profile == "original" else 4096
        shapes = [("sorted-middle", n, n, 0), ("mixed-quarter", n, n // 2, 2),
                  ("below", n, 0, 0), ("above", n, 2 * n, 0)]
        if profile == "original":
            shapes.extend([("sorted-quarter", n, n // 2, 0), ("sorted-predecessor", n, n - 1, 0),
                           ("sorted-successor", n, n + 1, 0), ("mixed-middle", n, n, 2),
                           ("small-sorted-middle", n // 4, n // 4, 0),
                           ("small-mixed-middle", n // 4, n // 4, 2)])
        return [Case(f"{name}-width{width}-{stage}", size, q, shape, width, region, 1 if size > 4096 else 4)
                for name, size, q, shape in shapes for width in (127, 256)
                for region, stage in ((0, "lifecycle"), (1, "split"))]
    if family == "record":
        return [Case(name, 6, index, 0, 0, 1, 32768) for index, name in enumerate(
            ("natural", "reversed", "equal", "high"))]
    raise ValueError(family)


def fold(state, value):
    return (33 * state + value) & MASK


def key(x, shape):
    if shape == 1:
        x = ((x ^ (x >> 30)) * 13787848793156543929) & MASK
        x = ((x ^ (x >> 27)) * 10723151780598845931) & MASK
        return x ^ (x >> 31)
    return x << 8 if shape == 2 else x


def expected(family, case, salt):
    h = 7
    if family in ("map", "set"):
        for i in range(case.n): h = fold(h, (i + salt) ^ 90)
    elif family == "phases":
        for j in range(case.a):
            for i in range(case.n): h = fold(h, key(salt + (j & 255) + i, case.b) ^ 90)
    elif family == "removal":
        remaining = case.n
        for i in range(case.n):
            rank = (i * 2654435761 + 109) & (case.n - 1)
            if case.a & 1 and i % 4 == 0:
                h = fold(h, 257)
            else:
                h = fold(fold(h, rank), rank ^ 90)
                remaining -= 1
        h = fold(h, remaining)
    elif family == "packed":
        keys = range(1, 2 * case.n, 2)
        for k in keys:
            if k < case.a: h = fold(fold(h, k), k + 2000000)
        h = fold(h, 0xfeed)
        for k in keys:
            if k >= case.a: h = fold(fold(h, k), k + 2000000)
    elif family == "record":
        frames = json.loads((SOURCES / "record/frames.json").read_text())["records"]
        data = bytes.fromhex(frames[case.name])
        records = sorted((data[i:i+8] for i in range(0, len(data), 8)), key=lambda v: int.from_bytes(v[4:], "little"))
        h = 17
        for b in b"".join(records): h = (h * 131 + b) & MASK
    return h


def sibling_ticks(cpu):
    if cpu is None: return None
    row = next(s for s in Path("/proc/stat").read_text().splitlines() if s.startswith(f"cpu{cpu} "))
    v = list(map(int, row.split()[1:]))
    return v[0] + v[1] + v[2] + v[5] + v[6] + v[7]


def observe(exe, family, case, salt, calls, *, prefix=(), env=None, sibling=None):
    want = expected(family, case, salt)
    argv = [*prefix, exe, case.n, case.a, case.b, case.c, salt, case.region, calls, want]
    ticks = sibling_ticks(sibling)
    p = subprocess.run(list(map(str, argv)), capture_output=True, text=True, env=env)
    busy = None if ticks is None else sibling_ticks(sibling) - ticks
    if p.returncode:
        raise RuntimeError(f"{exe.name} {case.name}, exit {p.returncode}\n{p.stderr[-1400:]}")
    digest, elapsed, marked, run_wall, run_cpu, *fields = map(int, p.stdout.split())
    if digest != want or marked != calls:
        raise RuntimeError(f"{exe.name} {case.name} failed its independent readback")
    return dict(digest=digest, calls=calls, elapsed_ns=elapsed, process_window_wall_ns=run_wall,
                process_window_cpu_ns=run_cpu, sibling_busy_ticks=busy, **dict(zip(ALLOC_FIELDS, fields)))


def selected_for_guest(family, case):
    if family in ("map", "set"): return case.n in (0, 1, 4)
    if family == "phases": return case.b == 0 and case.c == 0 and case.region in (1, 2, 3)
    if family == "removal": return case.a == 0 and case.n == 128
    if family == "packed": return case.c == 127 and case.name.startswith("mixed-quarter")
    return case.a in (0, 2)


def run(args, output):
    start = time.monotonic()
    if args.cpu is not None: os.sched_setaffinity(0, {args.cpu})
    build = Build(args, output)
    products = build.defaults(args.family) if args.family in ("map", "set") else getattr(build, args.family)()
    frames = cases(args.family, args.profile)
    executables = {p.role: {metric: build.executable(args.family, p, metric) for metric in args.metrics}
                   for p in products}
    eligible = {c.name: [p.role for p in products if not p.shapes or c.b in p.shapes] for c in frames}
    custody = []
    if args.family in ("map", "set"): custody = first_owners(build, args.family, output / "custody")
    if args.family == "removal": custody = removal_owners(build, output / "custody")
    if args.family == "packed": custody = packed_owners(build, output / "custody")
    raw, resources, guests, traces, checks = [], [], [], [], []
    for c in frames:
        for role in eligible[c.name]:
            exes = executables[role]
            metric = "elapsed" if "elapsed" in exes else next(iter(exes))
            checks.append(dict(case=c.name, role=role, **observe(exes[metric], args.family, c, 5, 0)))
            if "allocation" in exes:
                resources.append(dict(case=c.name, role=role, **observe(exes["allocation"], args.family, c, 5, 1)))
            if "instructions" in exes and selected_for_guest(args.family, c):
                path = output / ("callgrind." + role + "." + c.name)
                command = [args.valgrind, "--quiet", "--tool=callgrind", "--instr-atstart=no",
                           "--collect-atstart=no", "--callgrind-out-file=" + str(path)]
                observe(exes["instructions"], args.family, c, 5, 1, prefix=command)
                count = int(re.search(r"^totals: (\d+)", path.read_text(), re.M)[1])
                if not count: raise RuntimeError("The marked guest-instruction region was empty")
                guests.append(dict(case=c.name, role=role, guest_instructions=count))
            if args.syscalls and "allocation" in exes and args.family == "phases" and c.b == 0 and c.region in (1, 3):
                for disabled in (False, True):
                    env = os.environ | {"XATU_STRACE": "1"}
                    if disabled: env["XATU_NO_TRIM"] = "1"
                    path = output / ("strace." + role + "." + c.name + "." + str(int(disabled)))
                    obs = observe(exes["allocation"], args.family, c, 5, 1, env=env,
                                  prefix=["strace", "-qq", "-e", "trace=brk,write", "-o", str(path)])
                    between = path.read_text().split("XATU_BEGIN")[1].split("XATU_END")[0]
                    traces.append(dict(case=c.name, role=role, trim_disabled=disabled,
                                       brk_calls=len(re.findall(r"^brk\(", between, re.M)), **obs))
    if "elapsed" in args.metrics:
        rng = random.Random(args.seed)
        for block in range(args.blocks):
            order = frames[:]
            rng.shuffle(order)
            for c in order:
                roles = eligible[c.name][:]
                rng.shuffle(roles)
                for role in roles:
                    salt = 5
                    modes = (False, True) if platform.system() == "Linux" and args.family == "phases" and c.b == 0 and c.region in (1, 3) else (False,)
                    modes = list(modes)
                    rng.shuffle(modes)
                    for disabled in modes:
                        env = os.environ | ({"XATU_NO_TRIM": "1"} if disabled else {})
                        row = observe(executables[role]["elapsed"], args.family, c, salt, c.repeats, env=env, sibling=args.sibling)
                        raw.append(dict(block=block, case=c.name, role=role, trim_disabled=disabled, **row))
    clocks = []
    for name, role, disabled in sorted({(r["case"], r["role"], r["trim_disabled"]) for r in raw}):
        values = [r["elapsed_ns"] / r["calls"] for r in raw if (r["case"], r["role"], r["trim_disabled"]) == (name, role, disabled)]
        clocks.append(dict(case=name, role=role, trim_disabled=disabled, ns_per_call=statistics.median(values)))
    return dict(family=args.family, profile=args.profile, source_revisions=([RECORD_INITIAL, BASE] if args.family == "record" else [PACKED_BASE if args.family == "packed" else BASE]), cpu=args.cpu, seed=args.seed,
                blocks=args.blocks, elapsed_seconds=time.monotonic()-start, platform=platform.platform(),
                inputs=[vars(c) for c in frames], custody=custody, checks=checks, allocations=resources, guest=guests,
                allocator_syscalls=traces, observations=raw, clocks=clocks)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--family", choices=("map", "set", "phases", "removal", "packed", "record"), required=True)
    cli.add_argument("--before-core", type=Path, default=os.getenv("VIVE_BENCH_BEFORE_CORE"),
                     help="add the prepared pre-unification Core checkout")
    cli.add_argument("--after-core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    cli.add_argument("--out", type=Path)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--cpu", type=int)
    cli.add_argument("--sibling", type=int, help="record the sibling’s busy CPU ticks for each elapsed process")
    cli.add_argument("--blocks", type=int, default=3)
    cli.add_argument("--seed", type=int, default=1049)
    cli.add_argument("--metrics", type=lambda v: v.split(","), default=["elapsed", "allocation"] if platform.system() == "Linux" else ["elapsed"])
    cli.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    cli.add_argument("--syscalls", action="store_true")
    cli.add_argument("--cc", default=os.environ.get("CC", "clang"))
    cli.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    cli.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    cli.add_argument("--valgrind", default="valgrind")
    cli.add_argument("--objcopy", default="objcopy")
    cli.add_argument("--comparator-object", type=Path)
    cli.add_argument("--link-args", action="append", default=[])
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-xatu-") as temporary:
        out = (args.out or Path(temporary)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        result = run(args, out)
    body = json.dumps(result, separators=(",", ":")) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(body)
    else: print(body, end="")


if __name__ == "__main__":
    main()
