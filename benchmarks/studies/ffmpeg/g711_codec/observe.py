#!/usr/bin/env python3
"""Observe the original warmed FFmpeg G.711 packet caller, balanced pairs or macOS PC samples."""
import argparse
import csv
import io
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
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from corpus import CASES, FRAMES, inputs
from build import HERE, PINS, ROOT

sys.path.insert(0, str(HERE.parent))
import sibling_ticks

RECORDS = {"arithmetic": "mac-codec-original", "table": "mac-codec-tabulated", "map": "mac-codec-map"}
RATE_FIELDS = ("stock_Msamples_s", "vive_Msamples_s", "paired_vive_over_stock_ns", "paired_p25", "paired_p75")


def command(actor, case, cycles, directory, output=None):
    direction, law, packet = case
    kind = "s16le" if direction == "encode" else law
    return [actor, direction, "pcm_" + law, str(packet), str(cycles), directory / (kind + ".input"),
            *([output] if output else [])]


def invoke(actor, case, cycles, directory, output=None):
    result = subprocess.check_output(command(actor, case, cycles, directory, output), text=True)
    elapsed, packets, samples = map(int, result.split())
    if (packets, samples) != (FRAMES // case[2] * cycles, FRAMES * cycles):
        raise ValueError(f"{case} returned {packets} packets and {samples} samples")
    return {"nanoseconds": elapsed, "packets": packets, "samples": samples}


def verify(actors, directory, cases=CASES):
    expected = inputs(directory)
    verified = {}
    for name, actor in actors.items():
        count = 0
        for case in cases:
            destination = directory / (name + ".output")
            invoke(actor, case, 0, directory, destination)
            reference = expected[case[:2]]
            if destination.read_bytes() != reference:
                raise ValueError(f"{name} {case} differs from the independently expanded G.711 domain")
            count += len(reference)
            destination.unlink()
        verified[name] = {"cases": len(cases), "samples": FRAMES * len(cases), "bytes": count}
    return verified


def paired_cases(blocks, seed):
    rng = random.Random(seed)
    for block in range(blocks):
        order = CASES.copy()
        rng.shuffle(order)
        for case in order:
            yield block, case, (block + CASES.index(case)) % 2 == 0


def statistics_for(groups, candidate):
    result = {}
    for case in CASES:
        cells = [g["arms"] for g in groups if tuple(g["case"]) == case and g["admitted"]]
        rates = [statistics.median(row[arm]["samples"] * 1000 / row[arm]["nanoseconds"] for row in cells)
                 for arm in ("stock", candidate)]
        ratios = [row[candidate]["nanoseconds"] / row["stock"]["nanoseconds"] for row in cells]
        p25, middle, p75 = statistics.quantiles(ratios, n=4, method="inclusive")
        result["-".join(map(str, case))] = dict(zip(RATE_FIELDS, [*rates, middle, p25, p75]))
    return result


def historical(args):
    reports = {}
    for role, directory in RECORDS.items():
        def record(name):
            path = "ports/ffmpeg/results/" + directory + "/" + name
            return subprocess.check_output(["git", "-C", args.repo, "show", PINS["records"] + ":" + path], text=True)
        metadata = json.loads(record("metadata.json"))
        rows = list(csv.DictReader(io.StringIO(record("timings.tsv")), delimiter="\t"))
        original_order = [(int(row["block"]), (row["direction"], row["law"], int(row["packet_samples"])))
                          for row in rows if row["position"] == "1"]
        if original_order != [(block, case) for block, case, _ in paired_cases(16, 711)]:
            raise ValueError(f"{role} original block and case order differs")
        groups = {}
        for row in rows:
            case = (row["direction"], row["law"], int(row["packet_samples"]))
            block = int(row["block"])
            group = groups.setdefault((block, case), {"case": case, "admitted": True, "arms": {}})
            arm = row["implementation"]
            first = (block + CASES.index(case)) % 2 == 0
            position = 1 if (arm == "stock") == first else 2
            if arm in group["arms"] or int(row["position"]) != position:
                raise ValueError(f"{role} {case} block {block} lost its original balanced order")
            observed = {key: int(row[key]) for key in ("nanoseconds", "samples", "packets")}
            if (observed["samples"], observed["packets"]) != (FRAMES * 16, FRAMES * 16 // case[2]):
                raise ValueError(f"{role} {case} original operation count differs")
            group["arms"][arm] = observed
        if len(rows) != 256 or len(groups) != 128 or any(set(g["arms"]) != {"stock", "vive"} for g in groups.values()):
            raise ValueError(f"{role} does not contain the original 16 complete paired blocks")
        summary = statistics_for(groups.values(), "vive")
        for row in csv.DictReader(io.StringIO(record("summary.tsv")), delimiter="\t"):
            key = "-".join(row[k] for k in ("direction", "law", "packet_samples"))
            if any(round(summary[key][metric], 3) != float(row[metric]) for metric in RATE_FIELDS):
                raise ValueError(f"{role} {key} differs from the published quartiles or throughput")
        reports[role] = {"rows": len(rows), "blocks": metadata["blocks"], "cycles": metadata["cycles_per_sample"],
                         "binary_bytes": metadata["binary_bytes"], "summary": summary}
        if role != "map":
            reports[role]["original_pc_samples"] = json.loads(record("profile.json"))
    return {"source_revision": PINS["records"], "original_actors": reports}


def product_actors(args, roles):
    root = args.cache.resolve() / "g711-codec/actors"
    missing = [role for role in roles if not (root / role / "build.json").is_file()]
    if missing:
        build = [sys.executable, HERE / "build.py", "--repo", args.repo, "--cache", args.cache, "--roles", *missing]
        if args.archive:
            build += ["--archive", args.archive]
        subprocess.run(build, check=True)
    return {role: root / role / "resident" for role in roles}


def clocks(args, work):
    if args.blocks < 2 or args.blocks % 2 or args.cycles < 1:
        raise ValueError("use an even number of blocks and at least one corpus cycle")
    roles = ("stock", args.role)
    actors = product_actors(args, roles)
    verified = verify(actors, work)
    sibling = sibling_ticks.sibling_of(args.cpu)
    if args.idle_sibling and sibling is None:
        raise ValueError("idle-sibling admission requires a Linux CPU with a physical sibling")
    groups = []
    for block, case, stock_first in paired_cases(args.blocks, args.seed):
        arms = roles if stock_first else tuple(reversed(roles))
        for attempt in range(20):
            before = sibling_ticks.sample(sibling)
            measurements = {name: invoke(actors[name], case, args.cycles, work) for name in arms}
            ticks = sibling_ticks.delta(sibling, before, sibling_ticks.sample(sibling))
            admitted = not args.idle_sibling or ticks["sibling_busy_jiffies"] == 0
            groups.append({"block": block, "case": case, "attempt": attempt, "order": arms,
                           "admitted": admitted, "arms": measurements, **ticks})
            if admitted:
                break
        else:
            raise RuntimeError(f"sibling remained active for {case} in block {block}")
    return {"role": args.role, "seed": args.seed, "blocks": args.blocks, "cycles": args.cycles,
            "corpus_samples": FRAMES, "cpu": args.cpu, "idle_sibling_required": args.idle_sibling,
            "verified": verified, "groups": groups, "summary": statistics_for(groups, args.role),
            "products": {name: json.loads((path.parent / "build.json").read_text()) for name, path in actors.items()}}


def read_sample(path):
    text = path.read_text()
    call_graph = text.split("Call graph:", 1)[1].split("Sort by top of stack", 1)[0]
    thread = re.search(r"^\s*(\d+)\s+Thread_\S+.*com\.apple\.main-thread", call_graph, re.MULTILINE)
    if not thread:
        raise ValueError(f"main thread sample count missing from {path}")
    flat = text.split("Sort by top of stack", 1)[1].split("Binary Images:", 1)[0]
    leaves = [(int(n), symbol.strip()) for symbol, n in re.findall(
        r"^\s*(.+?)\s+\(in .+?\)\s+(\d+)\s*$", flat, re.MULTILINE)]
    if not leaves:
        raise ValueError(f"no sampled leaf symbols in {path}")
    count, symbol = max(leaves)
    return {"thread_samples": int(thread.group(1)), "top_symbol": symbol, "samples_with_symbol_at_top": count}


def profiles(args, work):
    if sys.platform != "darwin":
        raise ValueError("the original PC observer uses macOS sample")
    treatments = ("arithmetic", "table") if args.all_profiles else ("arithmetic",)
    directions = ("encode", "decode") if args.all_profiles else ("decode",)
    actors = product_actors(args, ("stock", *treatments))
    verified = verify(actors, work, CASES if args.all_profiles else (("decode", "mulaw", 4096),))
    observations = []
    for treatment in treatments:
        for role in ("stock", treatment):
            for direction in directions:
                case = (direction, "mulaw", 4096)
                probe = invoke(actors[role], case, 32, work)
                cycles = max(32, int(2.8e9 * 32 / probe["nanoseconds"]))
                path = work / f"{treatment}-{role}-{direction}.sample.txt"
                with subprocess.Popen(command(actors[role], case, cycles, work), stdout=subprocess.PIPE, text=True) as child:
                    time.sleep(0.04)
                    subprocess.run(["/usr/bin/sample", str(child.pid), "1", "1", "-file", path], check=True)
                    result = child.communicate()[0]
                    if child.returncode:
                        raise subprocess.CalledProcessError(child.returncode, child.args)
                _, packets, samples = map(int, result.split())
                if packets != FRAMES // 4096 * cycles or samples != FRAMES * cycles:
                    raise ValueError(f"{role} {direction} sampled a partial corpus")
                observations.append({"treatment": treatment, "role": role, "case": case,
                                     "duration_seconds": 1, "interval_ms": 1, "cycles": cycles,
                                     "packets": packets, "samples": samples, **read_sample(path)})
    return {"verified": verified, "observations": observations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("clock", "history", "profile"))
    parser.add_argument("role", nargs="?", choices=("arithmetic", "table", "map", "checked"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--all-profiles", action="store_true",
                        help="collect all eight original macOS arithmetic and table codec profiles")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_CACHE", tempfile.gettempdir())))
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--blocks", type=int, default=2)
    parser.add_argument("--cycles", type=int, default=1)
    parser.add_argument("--seed", type=int, default=711)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--idle-sibling", action="store_true")
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    if args.action == "clock" and args.role is None:
        parser.error("clock requires a named codec treatment")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="g711-observe-") as temporary:
        work = args.artifacts.resolve() if args.artifacts else Path(temporary)
        work.mkdir(parents=True, exist_ok=True)
        if args.action == "history":
            result = historical(args)
        elif args.action == "clock":
            result = clocks(args, work)
        else:
            result = profiles(args, work)
        result["host"] = {"platform": platform.platform(), "arch": platform.machine()}
        if sys.platform == "darwin":
            result["host"]["cpu"] = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
        elif Path("/proc/cpuinfo").is_file():
            result["host"]["cpu"] = re.search(r"^model name\s+: (.+)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE).group(1)
        (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({k:v for k,v in result.items() if k != "groups"}, indent=2))


if __name__ == "__main__":
    main()
