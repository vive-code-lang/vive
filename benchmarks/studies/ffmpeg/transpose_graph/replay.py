"""Measure the original single-threaded, warmed FFmpeg transpose graphs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = ROOT / "ports/ffmpeg/transpose"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


bench = module("transpose_bench", PORT / "bench.py")
tiles = module("transpose_tiles", PORT / "experiments/tiles/compare.py")
COHORTS = {
    "initial": ("base", ("stock", "baseline")),
    "maintained": ("maintained_base", ("stock", "maintained-write")),
    "dispatch": ("base", tiles.first.ARMS),
    "tiles-maintained": ("maintained", tiles.MAINTAINED),
    "tiles-residual-quiet": ("residual", tiles.RESIDUAL),
    "tiles-residual-overlap": ("residual", tiles.RESIDUAL),
}
FULL_DIGEST = 13680970157252411392


def jobs(profile, full):
    cells = [(*c, 0) for c in bench.CASES]
    if profile.startswith("tiles-"):
        cells += [("rgba", (1280, 720), dr, pad) for pad in (16, 32) for dr in ("clock", "cclock")]
    if full:
        return cells
    return [("rgb24", (321, 183), "clock", 0),
            ("yuv420p", (321, 183), "cclock", 0),
            ("rgba", (1280, 720), "cclock", 16 if profile.startswith("tiles-") else 0)]


def argv(program, case, frames, cpu):
    fmt, wh, dr, pad = case
    command = bench.workload(program["path"], (fmt, wh, dr), frames)
    if program["pitch"]:
        command.append(str(pad))
    return (["taskset", "-c", str(cpu)] if cpu is not None else []) + command


def observe(program, case, cpu):
    output = subprocess.run(argv(program, case, 0, cpu), capture_output=True, check=True)
    if len(output.stdout) != 2 * bench.active_bytes(case[:3]):
        raise ValueError(f"{case}: incomplete visible frames")
    pitches = [list(map(int, line.split()[1:])) for line in output.stderr.decode().splitlines()
               if line.startswith("PITCH ")]
    return output.stdout, pitches


def admit(programs, roles, cells, cpu, witnesses):
    records = []
    for case in cells:
        pixels, pitches = observe(programs["stock"], case, cpu)
        for role in roles[1:]:
            if observe(programs[role], case, cpu) != (pixels, pitches):
                raise ValueError(f"{role} differs from stock on {case}")
        fmt, (w, h), dr, pad = case
        if pad:
            plain, base = observe(programs["stock"], (fmt, (w, h), dr, 0), cpu)
            if plain != pixels or base[0][2] != pitches[0][2] or pitches[0][1] - base[0][1] != 4 * pad:
                raise ValueError(f"padding changed visible output or unexpected pitch on {case}")
        if witnesses:
            witnesses.mkdir(parents=True, exist_ok=True)
            (witnesses / f"{fmt}-{w}x{h}-{dr}-{pad}.raw").write_bytes(pixels)
        records.append(dict(format=fmt, width=w, height=h, direction=dr, extra_pixels=pad,
                            visible_bytes=len(pixels), frames=2, pitches=pitches,
                            output_sha256=hashlib.sha256(pixels).hexdigest()))
    return records


def orders(rng, roles, cells):
    if len(roles) == 2:
        return {cell: [(roles[i], roles[1-i]) for i in rng.sample([0, 1] * 6, 12)] for cell in cells}
    if len(roles) == 4:
        return tiles.first.orders(rng, cells)
    tiles.CASES, tiles.ARMS = cells, roles
    return tiles.order(rng)


def compete(programs, cpu, started, stop, events):
    historical = json.loads((PORT / "experiments/tiles/macos-arm64/coexistence.json").read_text())
    tape = [row["app"] for row in historical["residual_overlap"]["children"]]
    prefix = ["taskset", "-c", str(cpu)] if cpu is not None else []
    try:
        for role in itertools.cycle(tape):
            start = time.monotonic_ns()
            child = subprocess.Popen([*prefix, programs[role], "65536", "0", "128"], stdout=subprocess.PIPE)
            started.set()
            stdout, _ = child.communicate()
            end = time.monotonic_ns()
            digest, elapsed = map(int, stdout.split())
            if child.returncode or digest != FULL_DIGEST or elapsed <= 0:
                raise ValueError(f"ordered_edits {role} failed its original lifecycle witness")
            events.append(dict(role=role, records=65536, mode=0, repeats=128, digest=digest,
                               start_ns=start, end_ns=end, elapsed_ns=elapsed))
            if stop.is_set():
                break
    finally:
        started.set()


def run(args):
    root = args.products.resolve()
    clients = json.loads((root / "clients.json").read_text())
    layout, roles = COHORTS[args.profile]
    programs = clients[layout]
    cells = jobs(args.profile, args.full)
    admission = admit(programs, roles, cells, args.cpu, args.witnesses)
    rng = random.Random(args.seed)
    schedule = orders(rng, roles, cells)
    blocks = 12 if args.full else 2
    events, samples = [], []
    started, stop = threading.Event(), threading.Event()
    with ThreadPoolExecutor(max_workers=1) as pool:
        competitor = None
        if args.profile == "tiles-residual-overlap":
            competitor = pool.submit(compete, clients["ordered_edits"], args.competitor_cpu, started, stop, events)
            started.wait()
            if competitor.done():
                competitor.result()
        start = time.monotonic_ns()
        try:
            for block in range(blocks):
                for cell in rng.sample(cells, len(cells)):
                    w, h = cell[1]
                    frames = max(4, (4000000 + w*h - 1)//(w*h)) if args.full else 4
                    for pos, role in enumerate(schedule[cell][block]):
                        proc = subprocess.run(argv(programs[role], cell, frames, args.cpu), capture_output=True, check=True)
                        ns = int(proc.stdout)
                        if ns <= 0:
                            raise ValueError(f"{role} returned a nonpositive graph time")
                        samples.append(dict(block=block, position=pos, cell=cells.index(cell), arm=role,
                                            frames=frames, elapsed_ns=ns))
        finally:
            finish = time.monotonic_ns()
            stop.set()
        if competitor:
            competitor.result()
    overlap = sum(max(0, min(e["end_ns"], finish) - max(e["start_ns"], start)) for e in events)
    cells_summary = []
    for i, cell in enumerate(cells):
        grouped = [{s["arm"]: s["elapsed_ns"]/s["frames"] for s in samples if s["block"] == b and s["cell"] == i}
                   for b in range(blocks)]
        ratios = {f"{n}/{d}": tiles.first.quant([g[n]/g[d] for g in grouped])
                  for d, n in itertools.combinations(roles, 2)}
        cells_summary.append(dict(cell=i, ns_per_frame={n: statistics.median(g[n] for g in grouped) for n in roles},
                                  paired_ratios=ratios))
    report = dict(profile=args.profile, host=platform.platform(), machine=platform.machine(), seed=args.seed,
                  graph_threads=1, graph_cpu=args.cpu, competitor_cpu=args.competitor_cpu, roles=roles,
                  blocks=blocks, full=args.full, admission=admission, samples=samples, cells=cells_summary,
                  process_window_ns=finish-start, concurrent_ns=overlap, competitor=events)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{args.profile}: {len(cells)} complete frame pairs, {len(roles)} arms, {len(samples)} resident graph clocks")
    for receipt, row in zip(admission, cells_summary):
        times = "  ".join(f"{arm} {ns/1000:.2f} µs" for arm, ns in row["ns_per_frame"].items())
        print(f"{receipt['format']} {receipt['width']}×{receipt['height']} {receipt['direction']} "
              f"pad {receipt['extra_pixels']}  {times} per frame")
    if events:
        print(f"{len(events)} ordered-edit processes overlapped {100*overlap/(finish-start):.3f}% of the measured process window")
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=COHORTS)
    p.add_argument("--products", type=Path, default=Path(os.environ.get("VIVE_TRANSPOSE_GRAPHS",
                   ROOT / ".research-cache/benchmarks/transpose-graphs")))
    p.add_argument("--full", action="store_true", help="original 12-block schedule, dimensions and frame counts")
    p.add_argument("--seed", type=int, default=23908)
    p.add_argument("--cpu", type=int, help="pin each graph process on Linux")
    p.add_argument("--competitor-cpu", type=int, help="pin the ordered_edits competitor on Linux")
    p.add_argument("--witnesses", type=Path, help="write the two complete verified visible frames per shape")
    p.add_argument("--output", type=Path)
    run(p.parse_args())


if __name__ == "__main__":
    main()
