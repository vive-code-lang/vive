"""Observe whole nativeC guest instructions and the reachable-result construction calls."""
import argparse
from contextlib import nullcontext
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.studies.core.compiler_exports.replay import observe_ir
from benchmarks.studies.core.compiler_trials.prepare import build, fetch_revision
from benchmarks.toolchain_sources import issuer_lock, prepare_core, restore_program

TRIAL = json.loads((HERE / "study.json").read_text())
CASES = json.loads((HERE / "instruction-cases.json").read_text())
PREDICATES = {
    "zip_idx": lambda caller, callee: "CheckedProc_reachable" in caller and "zipIdx" in callee,
    "filter": lambda caller, callee: "CheckedProc_reachable" in caller and "filterTR" in callee,
    "collect": lambda caller, callee: callee == "l_Vive_Values_CheckedProc_reachable_collect",
    "reachable": lambda caller, callee: callee == "l_Vive_Values_CheckedProc_reachable",
}


def linear_input(path):
    path.write_text("import storage\nproc linear in input:word out?:word ok input out err input\n  set out input\n"
                    + "  add out out 1\n" * 4094 + "  return ok\nend\n")
    return ["export", path, "linear", "vive_reach_probe"]


def source_inputs(repo, cache, names):
    root = cache / "inputs" / TRIAL["seed_base"]
    with issuer_lock(root):
        sources = [CASES["cases"][name]["argv"][1] for name in names if name != "linear"]
        missing = [source for source in sources if not (root / source).is_file()]
        if missing:
            fetch_revision(repo, TRIAL["seed_base"])
            for source in missing:
                restore_program(repo, TRIAL["seed_base"], source, root)
    return root


def source_tools(args, cache, names):
    pairs = {}
    if any(n != "linear" for n in names):
        pairs["stock"] = ("seed", TRIAL["seed_base"], None)
        pairs["walk"] = ("S", TRIAL["candidate_parent"], TRIAL["seed_base"])
    if "linear" in names:
        pairs["baseline"] = ("N", TRIAL["stock"], None)
        pairs["selected"] = ("T", TRIAL["candidate"], TRIAL["stock"])
    products = {}
    for name, (role, revision, base) in pairs.items():
        early = name in ("stock", "walk")
        # The initial stock issuer is also the incremental seed of the elapsed experiment.
        container = cache / ("source/initial-collector" if name == "walk" else "source/" + role)
        public = base or revision
        if not (container / "issuers" / revision / "revision").is_file():
            fetch_revision(args.repo, public)
        core = prepare_core(args.repo, container, revision, base=base, patch=HERE / "collector.patch" if base else None)
        cores = {role: core}
        if name == "walk":
            cores["seed"] = products["stock"].parents[3]
        receipt_root = cache / "instruction-build" if early else cache
        build(receipt_root, cores, role, lake_for(core, args.lake), args.threads)
        products[name] = core / ".lake/build/bin/nativeC"
    return products


def observe(name, images, inputs, work, valgrind):
    current = name == "linear"
    spec = linear_input(work / "linear.vive") if current else [
        inputs / value if value.endswith(".vive") else value for value in CASES["cases"][name]["argv"]]
    records = {}
    expected = None
    for role in ("baseline", "selected") if current else ("stock", "walk"):
        prefix = work / f"{name}-{role}"
        profile = prefix.with_suffix(".cg")
        command = [valgrind, "--tool=callgrind", "--callgrind-out-file=" + str(profile), images[role], *spec]
        started = perf_counter_ns()
        with prefix.with_suffix(".stdout").open("wb") as stdout, prefix.with_suffix(".stderr").open("wb") as stderr:
            subprocess.run(command, cwd=inputs / "core", stdout=stdout, stderr=stderr, check=True)
        elapsed = perf_counter_ns() - started
        output = prefix.with_suffix(".stdout").read_bytes()
        if expected is not None and output != expected:
            raise ValueError(f"{name} changed the complete compiler output")
        expected = output
        counts = observe_ir(profile, predicates=PREDICATES)
        records[role] = {"guest": counts, "output_bytes": len(output), "diagnostic_wall_ns": elapsed}
    return records


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks" / TRIAL["id"])
    p.add_argument("--images", type=Path, help="original stock, walk, baseline and selected nativeC directories")
    p.add_argument("--inputs", type=Path, help="original repository-shaped program tree")
    p.add_argument("--lake")
    p.add_argument("--threads", type=int)
    p.add_argument("--valgrind", default=shutil.which("valgrind") or "valgrind")
    p.add_argument("--full", action="store_true", help="run eight earlier operations and the separate later straight-line export")
    p.add_argument("--case", action="append", choices=[*CASES["cases"], "linear"])
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    names = args.case or ([*CASES["cases"], "linear"] if args.full else ["cavlc"])
    if args.images:
        if not args.inputs:
            p.error("--images requires the matching --inputs")
        products = {k: args.images.resolve() / k / "nativeC" for k in ("stock", "walk", "baseline", "selected")}
        inputs = args.inputs.resolve()
    else:
        cache = args.cache.resolve()
        products = source_tools(args, cache, names)
        inputs = args.inputs.resolve() if args.inputs else source_inputs(args.repo, cache, names)
    (inputs / "core").mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="vive-collector-ir-") if not args.artifacts else nullcontext(args.artifacts.resolve()) as tmp:
        work = Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        result = {"study": CASES["study"], "cases": {name: observe(name, products, inputs, work, args.valgrind) for name in names}}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({"output": str(args.output), "case_pairs": len(names)}))
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
