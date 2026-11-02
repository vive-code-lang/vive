"""Replay a historical Core compiler source experiment through its actual command-line tools."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns, sleep

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
from analysis import estimates
from clock import image, one, schedule, sibling, ticks
from prepare import build, lake_for, sources


def grade_history(directory, study):
    with gzip.open(directory / "original-samples.json.gz", "rt") as handle:
        tape = json.load(handle)
    rows = [dict(zip(tape["columns"], values, strict=True)) for values in tape["rows"]]
    cases = list(study["commands"])
    observed = [(row["block"], row["case"], row["slot"], row["arm"]) for row in rows]
    blocks = len({row["block"] for row in rows})
    if observed != list(schedule(cases, blocks, cases, "ANST")):
        raise ValueError("The retained child observations differ from the original balanced schedule")
    if any(r["status"] != study["commands"][r["case"]]["status"] for r in rows):
        raise ValueError("The retained child status differs from its original command")
    effects = estimates(rows, study["groups"])
    published = json.loads((directory / "original-effects.json").read_text())
    if effects != published:
        raise ValueError("The retained elapsed observations did not reproduce the published block intervals")
    return {"children": len(rows), "cases": len(cases), "blocks": blocks,
            "effect_percent": effects, "sibling_busy_child_intervals": sum(bool(r["sibling_ticks"]) for r in rows)}


def arguments(case, inputs, binary):
    return [binary, *(inputs / arg if arg.endswith(".vive") else arg for arg in case["argv"])]


def qualify(study, products, inputs, runtime, cases, work, cc):
    cwd = inputs / study["cwd"]
    records = {}
    for tag in cases:
        case = study["commands"][tag]
        control = None
        measurements = {}
        for arm, directory in products.items():
            command = arguments(case, inputs, directory / case["tool"])
            row = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True)
            prefix = work / (tag + "-" + arm)
            prefix.with_suffix(".stdout").write_bytes(row.stdout)
            prefix.with_suffix(".stderr").write_bytes(row.stderr)
            object_code = b""
            if case["argv"][:1] == ["export"]:
                path = prefix.with_suffix(".o")
                subprocess.run([cc, "-x", "c", "-std=c11", "-O2", "-I", runtime, "-c", "-", "-o", path],
                               input=row.stdout, check=True, cwd=cwd)
                object_code = path.read_bytes()
            observation = (row.returncode, row.stdout, row.stderr, object_code)
            if row.returncode != case["status"] or control is not None and observation != control:
                raise ValueError(f"The complete compiler output differs for {tag} in {arm}")
            control = observation
            measurements[arm] = {"status": row.returncode, "stdout_bytes": len(row.stdout),
                                 "stderr_bytes": len(row.stderr), "object_bytes": len(object_code)}
        records[tag] = measurements
    return records


def measure(study, products, inputs, cases, blocks, cpu, idle_seconds):
    partner = sibling(cpu)
    observed_cpus = [n for n in (cpu, partner) if n is not None]
    known = {arm: {name: image(directory / name) for name in ("nativeC", "vive")} for arm, directory in products.items()}
    if len(products) == 4:
        for left, right in (("A", "N"), ("S", "T")):
            for tool in ("nativeC", "vive"):
                same_file = (known[left][tool]["device"], known[left][tool]["inode"]) == (known[right][tool]["device"], known[right][tool]["inode"])
                if same_file or (products[left] / tool).read_bytes() != (products[right] / tool).read_bytes():
                    raise ValueError(f"{left} and {right} require two independently produced, byte-identical {tool} images")
    idle = None
    if idle_seconds:
        prior = ticks(observed_cpus)
        sleep(idle_seconds)
        now = ticks(observed_cpus)
        idle = {"seconds": idle_seconds, "busy_ticks": {n: now[n] - prior[n] for n in observed_cpus}}
    before = ticks(observed_cpus)
    start = perf_counter_ns()
    rows = []
    cwd = inputs / study["cwd"]
    for block, tag, slot, arm in schedule(list(study["commands"]), blocks, cases, products):
        case = study["commands"][tag]
        tool = case["tool"]
        command = arguments(case, inputs, products[arm] / tool)
        observed = one(command, cwd, case["status"], cpu, partner, known[arm][tool])
        rows.append({"block": block, "case": tag, "slot": slot, "arm": arm, **observed})
    total_ns = perf_counter_ns() - start
    after = ticks(observed_cpus)
    return {"rows": rows, "wall_ns": total_ns, "cpu": cpu, "sibling_cpu": partner,
            "busy_ticks": {n: after[n] - before[n] for n in observed_cpus},
            "images": known, "preceding_idle": idle, "effect_percent": estimates(rows, study["groups"])}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--study", required=True, type=Path)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path)
    p.add_argument("--profile", choices=("quick", "original"), default="quick")
    p.add_argument("--case", action="append", help="repeat to select original commands")
    p.add_argument("--blocks", type=int)
    p.add_argument("--cpu", type=int, help="pin Linux compiler processes and record their hardware sibling")
    p.add_argument("--idle-seconds", type=float, default=0, help="observe worker and sibling busy ticks before the clock")
    p.add_argument("--lake")
    p.add_argument("--cc", default=shutil.which("clang") or "cc")
    p.add_argument("--threads", type=int, help="Lean threads per build")
    p.add_argument("--jobs", type=int, default=1, help="number of concurrent cold builds")
    p.add_argument("--images", type=Path, help="prepared A/N/S/T compiler directories with a shared runtime directory")
    p.add_argument("--inputs", type=Path, help="matching repository-shaped source tree for prepared images")
    p.add_argument("--history-only", action="store_true")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--artifacts", type=Path, help="directory for complete emitted text, diagnostics and Clang objects")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    manifest = args.study.resolve()
    study = json.loads(manifest.read_text())
    original = args.profile == "original"
    roles = ["A", "N", "S", "T"] if original else ["N", "T"]
    cases = args.case or (list(study["commands"]) if original else study["primary"])
    blocks = args.blocks if args.blocks is not None else (24 if original else 2)
    if set(cases) - study["commands"].keys() or not 1 <= blocks <= 24:
        p.error("choose original case names and one through 24 blocks")
    if args.history_only:
        result = {"study": study["id"], "historical": grade_history(manifest.parent, study)}
    else:
        if args.images:
            if not args.inputs:
                p.error("--images needs --inputs")
            products = {arm: args.images.resolve() / arm for arm in roles}
            inputs = args.inputs.resolve()
            runtime = args.images.resolve() / "runtime"
        else:
            cache = (args.cache or ROOT / ".research-cache/benchmarks" / study["id"]).resolve()
            all_roles = ["seed", "N", "T", "A", "S"] if original else roles
            cores, inputs = sources(args.repo, cache, manifest, all_roles)
            lake = lake_for(cores["N"], args.lake)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                for group in (all_roles[:3], all_roles[3:]):
                    list(pool.map(lambda arm: build(cache, cores, arm, lake, args.threads), group))
            products = {arm: cores[arm] / ".lake/build/bin" for arm in roles}
            runtime = cores["N"] / "runtime"
        result = {"study": study["id"], "profile": args.profile, "sources": {a: study["stock" if a in "AN" else "candidate"] for a in roles},
                  "cases": cases, "arms": roles}
        if args.prepare_only:
            result["images"] = {arm: str(path) for arm, path in products.items()}
        else:
            if args.cpu is not None:
                os.sched_setaffinity(0, {args.cpu})
            with TemporaryDirectory(prefix="vive-compiler-trial-") if args.artifacts is None else nullcontext(args.artifacts) as directory:
                work = Path(directory).resolve()
                work.mkdir(parents=True, exist_ok=True)
                result["qualification"] = qualify(study, products, inputs, runtime, cases, work, args.cc)
                result["clock"] = measure(study, products, inputs, cases, blocks, args.cpu, args.idle_seconds)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({"output": str(args.output), "study": study["id"],
                          "children": len(result.get("clock", {}).get("rows", [])),
                          "historical_children": result.get("historical", {}).get("children")}))
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
