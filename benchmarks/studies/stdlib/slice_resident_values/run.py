"""Replay the original resident-value slice traversal and its two Rust width controls."""
import argparse
from collections import defaultdict
import csv
import filecmp
import gzip
import importlib.util
import io
import itertools
import json
import os
from pathlib import Path
import shutil
from statistics import median, quantiles
import subprocess
import sys
import tempfile
import types

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
from prepare import locked, stage

ROLES = ("rust_literal", "vive", "rust_matched")
PAIRS = (("vive", "rust_literal"), ("vive", "rust_matched"), ("rust_matched", "rust_literal"))
MASK = 2**64 - 1


def historical():
    return json.loads(gzip.decompress((HERE / "history.json.gz").read_bytes()))


def lines(data):
    return [json.loads(line) for line in data.splitlines()]


def ratios(groups):
    out = io.StringIO()
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("kind", "n", "mode", "layout", "arm", "relative_to", "blocks",
                     "arm_ns", "other_ns", "q25", "median", "q75"))
    quartiles = {}
    for case, samples in sorted(groups.items()):
        for a, b in PAIRS:
            q = quantiles([r[a] / r[b] for r in samples], n=4, method="inclusive")
            quartiles[(*case, a, b)] = q
            writer.writerow((*case, a, b, len(samples), round(median(r[a] for r in samples)),
                             round(median(r[b] for r in samples)), *(f"{v:.5f}" for v in q)))
    return out.getvalue(), quartiles


def grade(files, witnesses):
    protocol = json.loads(files["strategies-protocol.json"])
    rows = lines(files["strategies-samples.jsonl"])
    attempts = lines(files["strategies-groups.jsonl"])
    cases = {tuple(c) for c in protocol["cases"]}
    by_pid = {r["pid"]: r for r in rows}
    admitted = defaultdict(list)
    blocks = defaultdict(set)
    for r in rows:
        kind, n, mode, layout = r["case"]
        digest, elapsed = map(int, r["stdout"].split())
        assert tuple(r["case"]) in cases and r["arm"] in ROLES
        assert r["status"] == 0 and r["affinity"] == [protocol["cpu"]] and not r["stderr"]
        assert elapsed == r["elapsed_ns"] and digest == witnesses[f"{n}:{mode}"][0] * r["repeats"] & MASK
    for group in attempts:
        case = tuple(group["case"])
        participants = [by_pid[pid] for pid in group["pids"]]
        assert [r["arm"] for r in participants] == group["order"] == protocol["orders"][group["block"]]
        assert all(tuple(r["case"]) == case and r["phase"] == "full" for r in participants)
        assert group["accepted"] == all(r["cpu_wall"] >= 0.98 and r["sibling_ticks"] == 0 for r in participants)
        if group["accepted"]:
            blocks[case].add(group["block"])
            admitted[case].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in participants})
    assert len(by_pid) == len(rows) and set(admitted) == cases
    assert all(len(admitted[c]) == 6 and blocks[c] == set(range(6)) for c in cases)
    table, q = ratios(admitted)
    selection = []
    for kind, n, mode in dict.fromkeys(tuple(c[:3]) for c in protocol["cases"]):
        key = (kind, n, mode)
        both = [q[(*key, l, "vive", "rust_literal")] for l in ("clock-first", "kernel-first")]
        faster = all(x[1] <= 0.95 and x[2] < 1 for x in both)
        slower = all(x[1] >= 1.05 and x[0] > 1 for x in both)
        selection.append({"kind": kind, "n": n, "mode": mode, "driver_first": both[0],
                          "kernel_first": both[1], "material": "faster" if faster else "slower" if slower else "neither"})
    result = {"cpu": protocol["cpu"], "sibling": protocol["sibling"], "seed": protocol["seed"],
              "target_ms": protocol["target_ms"], "cases": len(cases), "pilots": sum(r["phase"] == "pilot" for r in rows),
              "children": len(rows), "attempted_groups": len(attempts), "admitted_groups": sum(map(len, admitted.values())),
              "ratio_rows": len(q), "selection": selection}
    return result, table


def history_report(history):
    files = history["files"]
    result, table = grade(files, history["oracles"])
    assert table == files["strategies-ratios.tsv"] and result["selection"] == json.loads(files["selection.json"])
    assert result["children"] == 1938 and result["admitted_groups"] == 384
    startup = json.loads(files["startup/wrapper.json"])
    terminal = history["terminal"]
    observed = {r["pid"] for r in lines(files["strategies-samples.jsonl"])}
    observed.update((startup["pid"], json.loads(files["wrapper/wrapper.json"])["pid"]))
    for launch in (terminal["original_launches"], terminal["startup_launcher"]):
        observed.add(launch["supervisor"])
        observed.update(child["pid"] for child in launch["processes"])
    assert observed == set(terminal["ids"]) and json.loads(files["startup/exit.json"])["status"] == 1
    result.update({"mode": "original 175 ms", "source": terminal["source"],
                   "terminal_ids": len(terminal["ids"]), "unsampled_startup_wrapper": startup["pid"]})
    return result


def workload(tree):
    core = tree / "core"
    bench = types.ModuleType("bench")
    bench.__path__ = [str(core / "bench")]
    sys.modules["bench"] = bench
    spec = importlib.util.spec_from_file_location("resident_workload", core / "bench/slice-chunks/traversal/measure.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build(args, tree):
    core = tree / "core"
    destination = args.cache / "products"
    with locked(args.cache, "build"):
        if (destination / "build.json").is_file():
            return destination
        env = os.environ.copy()
        lake = shutil.which(args.lake) or args.lake
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env["PATH"]
        env["LEAN_PATH"] = str(core / ".lake/build/lib/lean")
        env["CC"] = args.cc
        if args.rustc:
            env["RUSTC"] = args.rustc
        elif shutil.which("rustup"):
            env["RUSTC"] = subprocess.check_output(
                ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
        if not all((core / ".lake/build/bin" / n).is_file() for n in ("vive", "nativeC")):
            with (args.cache / "lake.log").open("w") as log:
                subprocess.run([lake, "build", "vive", "nativeC"], cwd=core, env=env, stdout=log,
                               stderr=subprocess.STDOUT, check=True)
        harness = core / "bench/slice-chunks/traversal"
        with tempfile.TemporaryDirectory(dir=args.cache) as temp:
            out = Path(temp) / "products"
            out.mkdir()
            checked = {}
            for dispatch in ("literal", "matched"):
                sub = out / dispatch
                with (out / (dispatch + ".log")).open("w") as log:
                    subprocess.run([sys.executable, "-S", harness / "measure.py", "--rust-dispatch", dispatch, "--out", sub],
                                   cwd=core, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
                env_result = json.loads((sub / "environment.json").read_text())
                assert env_result["source"] == "281c8052c7fc863eab164836578a3db8488f5882"
                with (sub / "resident-mutation.tsv").open() as f:
                    mutations = list(csv.DictReader(f, delimiter="\t"))
                with (sub / "traversal-allocations.tsv").open() as f:
                    allocations = list(csv.DictReader(f, delimiter="\t"))
                assert len(mutations) == 384 and len(allocations) == 96
                checked[dispatch] = {"environment": env_result, "mutation_rows": len(mutations),
                                     "allocation_rows": len(allocations), "oracle_controls": 1152, "reference_controls": 96}
            products = {}
            for kind, layout in itertools.product(("traversal_word", "traversal_owner"), ("clock-first", "kernel-first")):
                vive = f"{kind}-vive-{layout}"
                assert filecmp.cmp(out / "literal" / vive, out / "matched" / vive, shallow=False)
                for label, dispatch, physical in (("vive", "literal", "vive"), ("rust_literal", "literal", "rust"),
                                                  ("rust_matched", "matched", "rust")):
                    name = f"{kind}-{label}-{layout}"
                    physical = Path(dispatch) / f"{kind}-{physical}-{layout}"
                    (out / name).symlink_to(physical)
                    products[name] = {"input": str(physical), "bytes": (out / physical).stat().st_size}
            (out / "build.json").write_text(json.dumps({"dispatches": checked, "programs": products}, indent=2) + "\n")
            out.rename(destination)
    return destination


def valgrind(products, module):
    modes = [(0, 0, False), (1, 1, True), (17, 1, False), (17, 4, True),
             (17, 7, True), (17, 9, False), (17, 10, True), (17, 11, False)]
    observed = []
    for (n, mode, mutation), kind, arm in itertools.product(modes, module.KINDS, ROLES):
        program = products / f"{kind}-{arm}-clock-first"
        env = os.environ.copy()
        if mutation:
            env["VIVE_TRAVERSAL_MUTATE_FIRST"] = "1"
        proc = subprocess.run(["valgrind", "--quiet", "--leak-check=full", "--errors-for-leak-kinds=all",
                               "--error-exitcode=70", program, str(n), str(mode), "3"], env=env,
                              capture_output=True, text=True, check=True)
        digest = int(proc.stdout.split()[0])
        assert not proc.stderr and digest == module.expected(n, mode, mutation) * 3 & MASK
        observed.append({"kind": kind, "n": n, "mode": mode, "mutated_first": mutation, "arm": arm, "digest": digest})
    return observed


def measure(args, products, module, history):
    protocol = json.loads(history["files"]["strategies-protocol.json"])
    cases = protocol["cases"]
    if not args.full and not args.all_cells:
        selected = {("traversal_word", 65536, 1), ("traversal_owner", 65536, 4), ("traversal_word", 4096, 2)}
        cases = [c for c in cases if tuple(c[:3]) in selected]
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    target = 175 if args.full else 30 if args.all_cells else 12
    out = args.out or Path(tempfile.mkdtemp(prefix="vive-slice-resident-"))
    out.mkdir(parents=True, exist_ok=True)
    for case in cases:
        for arm in ROLES:
            name = f"{case[0]}-{arm}-{case[3]}"
            if not (out / name).exists():
                (out / name).symlink_to((products / name).resolve())
    module.measure(out, cpu, [tuple(c) for c in cases], lambda kind, n, mode: module.expected(n, mode),
                   target, modes=protocol["modes"], seed=protocol["seed"], name="strategies")
    files = {p.name: p.read_text() for p in out.glob("strategies-*") if p.is_file()}
    result, table = grade(files, history["oracles"])
    (out / "strategies-ratios.tsv").write_text(table)
    result.update({"mode": "original schedule" if args.full else "all cells at 30 ms" if args.all_cells else "bounded",
                   "raw": str(out.resolve()), "products": str(products.resolve())})
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/slice-resident-values")
    p.add_argument("--history", action="store_true")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--build-only", action="store_true")
    p.add_argument("--valgrind", action="store_true", help="Repeat the 48 original leak and mutation checks")
    p.add_argument("--full", action="store_true", help="64 original cells, 175 ms calibration and six orders")
    p.add_argument("--all-cells", action="store_true", help="64 original cells at 30 ms")
    p.add_argument("--products", type=Path)
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC"))
    p.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    p.add_argument("--cpu", type=int)
    p.add_argument("--out", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    if args.products:
        args.products = args.products.resolve()
    history = historical()
    if args.history:
        result = history_report(history)
    else:
        tree = stage(args.repo.resolve(), args.cache.resolve())
        if args.stage_only:
            result = json.loads((tree / "source-stage.json").read_text())
        else:
            module = workload(tree)
            products = args.products or build(args, tree)
            result = json.loads((products / "build.json").read_text()) if args.build_only else measure(args, products, module, history)
            if args.valgrind:
                result["valgrind"] = valgrind(products, module)
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
