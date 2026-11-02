#!/usr/bin/env python3
"""Run the original owning-set source layout experiments on their checked lifecycles."""
import argparse
import fcntl
import gzip
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.legacy_hash_history.products import AFTER, BEFORE, SET, build, compiler, source
from benchmarks.studies.stdlib.legacy_hash_history.run import observe


def load(name):
    with gzip.open(HERE / name, "rt") as stream:
        return json.load(stream)


def prepare(args, programs, name, edition):
    if name in ("cpp", "rust"):
        return build(args, "release") / ("set-" + name)
    pin = {"original": SET, "before": BEFORE, "after": AFTER}[edition]
    library = programs["programs"][name]["library"] if edition == "original" else name
    dest = args.cache / "layout-screens" / pin / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    with (dest.parent / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (dest / "set-candidate").is_file():
            return dest / "set-candidate"
        sdk = compiler(args, pin)
        with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
            products = Path(temporary) / "products"
            products.mkdir()
            for file, origin in (("set.vive", "bench/owned-collections/set.vive"),
                                 ("records.vive", "bench/owned-collections/records.vive"),
                                 ("owned_hash_set.vive", "std/owned_hash_set.vive"),
                                 ("owned_hash_map.vive", "std/owned_hash_map.vive"),
                                 ("driver.c", "bench/owned-vector/driver.c")):
                contents = source(args, SET, "core/" + origin)
                if file == "set.vive":
                    contents = contents.replace(b"import ../../std/owned_hash_set.vive", b"import owned_hash_set.vive")
                (products / file).write_bytes(contents)
            patch = programs["library_edits"][library]
            if patch:
                subprocess.run(["patch", "--batch", "-s", "-p0"], cwd=products, input=patch, text=True, check=True)
            if edition == "after":
                for path in products.glob("*.vive"):
                    path.write_text(path.read_text().replace("import storage\n", ""))
            unit = products / "set.c"
            with unit.open("wb") as out:
                subprocess.run([sdk / ".lake/build/bin/nativeC", "export", products / "set.vive",
                                "set_run", "vive_owned_set"], stdout=out, check=True)
            if edition == "original" and name in programs["emitted_c_edits"]:
                subprocess.run(["patch", "--batch", "-s", "-p0"], cwd=products,
                               input=programs["emitted_c_edits"][name], text=True, check=True)
            body = products / "set.o"
            flags = ["-O3", "-march=x86-64-v3"]
            subprocess.run([args.cc, *flags, "-DVIVE_OBSERVE=0", "-I", sdk / "runtime", "-c", unit, "-o", body], check=True)
            subprocess.run([args.cc, *flags, "-DKERNEL=vive_owned_set", products / "driver.c", body,
                            "-lm", "-o", products / "set-candidate"], check=True)
            products.rename(dest)
    return dest / "set-candidate"


def grade_screen(rows):
    inputs = [(4096, 0), (4096, 1), (65536, 0), (65536, 1)]
    first = sorted((r for r in rows if (r["block"], r["records"], r["reserved"]) == ("0", "4096", "0")),
                   key=lambda r: int(r["position"]))
    shuffle = list(range(len(first)))
    random.Random(1969).shuffle(shuffle)
    names = [None] * len(first)
    for index, row in zip(shuffle, first):
        names[index] = row["app"]
    rng = random.Random(1969)
    orders = {}
    for key in inputs:
        cycle = names.copy()
        rng.shuffle(cycle)
        orders[key] = [cycle[i:] + cycle[:i] for i in range(len(names))]
    cases = inputs.copy()
    schedule = []
    for block in range(2 * len(names)):
        rng.shuffle(cases)
        for size, reserved in cases:
            schedule.extend((block, size, reserved, pos, name)
                            for pos, name in enumerate(orders[size, reserved][block % len(names)]))
    actual = [(int(r["block"]), int(r["records"]), int(r["reserved"]), int(r["position"]), r["app"]) for r in rows]
    if actual != schedule:
        raise ValueError("The saved source screen differs from the producer's seeded rotation")
    times = {(int(r["records"]), int(r["reserved"]), int(r["block"]), r["app"]): int(r["elapsed_ns"]) for r in rows}
    ratios = [[size, reserved, name, round(median(times[size, reserved, b, name] / times[size, reserved, b, "rust"]
                                                for b in range(2 * len(names))), 3)]
              for size, reserved in inputs for name in names]
    return {"children": len(rows), "roles": names, "complete_inputs": inputs,
            "paired_over_rust": ratios, "warmup_calls_in_original_plan": len(names) * len(inputs)}


def main():
    tables = load("original.json.gz")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--screen", action="append", choices=tuple(tables))
    parser.add_argument("--full", action="store_true", help="Run all eleven original schedules or the selected screens")
    parser.add_argument("--frozen", action="store_true", help="Compare distinct original checked libraries across both frozen issuers, Clang++ and Rust")
    parser.add_argument("--history-only", action="store_true")
    parser.add_argument("--cache", type=Path, default=Path(os.getenv("VIVE_LEGACY_HASH_CACHE", ROOT / ".research-cache/legacy-hash")))
    parser.add_argument("--issuers", type=Path)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.getenv("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int, default=349187)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.issuers = (args.issuers or args.cache / "issuers").resolve()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    programs = load("programs.json.gz")
    with (HERE.parent / "legacy_hash_history/inputs.json").open() as f:
        values = json.load(f)["ordered"]
    history = {}
    for panel, rows in tables.items():
        for row in rows:
            assert int(row["digest"]) == values[row["records"]][int(row["reserved"])]
        history[panel] = grade_screen(rows)
    selected = args.screen or (list(tables) if args.full else ["chain"])
    warmups, runs = [], []
    if args.frozen and not args.history_only:
        libraries = sorted({programs["programs"][r["app"]]["library"] for name in selected for r in tables[name] if r["app"] != "rust"})
        inputs = sorted({(int(r["records"]), int(r["reserved"])) for name in selected for r in tables[name]}) if args.full else [(4096, 1)]
        roles = [(name, edition) for name in libraries for edition in ("before", "after")] + [("cpp", "original"), ("rust", "original")]
        rng = random.Random(args.seed)
        for size, reserved in inputs:
            for block in range(2):
                order = roles.copy()
                rng.shuffle(order)
                for name, edition in order:
                    path = prepare(args, programs, name, edition)
                    runs.append(observe(path, size, reserved, 4, values[str(size)][reserved]) |
                                {"size": size, "reserved": reserved, "role": name, "edition": edition, "block": block})
    elif not args.history_only:
        for panel in selected:
            rows = tables[panel] if args.full else [r for r in tables[panel] if (r["records"], r["reserved"]) == ("4096", "1") and int(r["block"]) < 2]
            inputs = history[panel]["complete_inputs"] if args.full else [(4096, 1)]
            for size, reserved in inputs:
                for name in history[panel]["roles"]:
                    warmups.append(observe(prepare(args, programs, name, "original"), size, reserved, 4, values[str(size)][reserved]) |
                                   {"panel": panel, "size": size, "reserved": reserved, "role": name})
            for r in rows:
                size, reserved, repeats = map(int, (r["records"], r["reserved"], r["repeats"]))
                name = r["app"]
                runs.append(observe(prepare(args, programs, name, "original"), size, reserved, repeats, values[str(size)][reserved]) |
                            {"panel": panel, "size": size, "reserved": reserved, "role": name,
                             "block": int(r["block"]), "position": int(r["position"])})
    result = {"selected_screens": selected, "original": history, "source_children": len(runs),
              "scope": "original table analysis" if args.history_only else "frozen checked libraries" if args.frozen else "original checked and emitted source policies",
              "warmups": warmups, "observations": runs}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    else:
        print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
