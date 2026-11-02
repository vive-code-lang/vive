"""Time real Lean edit-to-compiler and edit-to-Clang-client boundaries."""
import argparse
import fcntl
import filecmp
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.core.dev_loop.clients import CLIENTS
from benchmarks.studies.core.dev_loop import organization
from benchmarks.studies.core.dev_loop.source import PAIRS, TARGETS, materialize, warm


HERE = Path(__file__).resolve().parent
PATCHES = {
    "png": ("table-conversion.patch", "table-conversion.patch"),
    "record-fields": ("withdraw-forwarding.patch", "withdraw-split-forwarding.patch"),
    "remaining": ("guard-removed.patch", "guard-removed.patch"),
    "remaining-import": ("guard-removed.patch", "guard-removed.patch"),
    "record-declarations": ("stock-record.patch", "trial-record.patch"),
    "slice-instruction": ("stock-slice.patch", "trial-slice.patch"),
}
CLIENTS.update(organization.CLIENTS)
PATCHES.update({name: tuple(edit + ".patch" for edit in edits)
                for name, (_, edits) in organization.FAMILIES.items()})


def clock():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic_ns(), round(usage.ru_utime * 1e9), round(usage.ru_stime * 1e9)


def elapsed(start):
    return dict(zip(("wall_ns", "child_user_ns", "child_system_ns"),
                    (end - prior for end, prior in zip(clock(), start))))


def children(pid):
    try:
        tasks = (Path("/proc") / str(pid) / "task").iterdir()
        return {int(item) for task in tasks for item in (task / "children").read_text().split()}
    except FileNotFoundError:
        return set()


def sample(pid, records):
    pending = [pid]
    while pending:
        child = pending.pop()
        pending.extend(children(child))
        proc = Path("/proc") / str(child)
        try:
            argv = proc.joinpath("cmdline").read_bytes().decode(errors="replace").split("\0")
            lean = next((Path(x).name for x in argv if x.endswith(".lean")), None)
            if lean and Path(argv[0]).name == "lean":
                fields = proc.joinpath("stat").read_text().rsplit(")", 1)[1].split()
                records[child] = dict(module=lean, user_ticks=int(fields[11]), system_ticks=int(fields[12]))
        except FileNotFoundError:
            continue


def build(root, targets, lake, out):
    out.mkdir(parents=True)
    log = out / "lake.log"
    records = {}
    with log.open("w") as stream:
        with subprocess.Popen([lake, "build", *targets], cwd=root / "core",
                              stdout=stream, stderr=subprocess.STDOUT) as child:
            while child.poll() is None:
                sample(child.pid, records)
                time.sleep(0.02)
            if child.returncode:
                raise RuntimeError(log.read_text()[-4000:])
    targets_built = [line.split("Built ", 1)[1].split()[0]
                     for line in log.read_text().splitlines() if "Built " in line]
    return targets_built, list(records.values())


def products(out):
    names = {"result-driver", "png-encode", "owned", "native", "returns", "host", "compare", "views.h"}
    return {str(path.relative_to(out)): path for path in out.rglob("*")
            if path.is_file() and (path.suffix in {".c", ".o", ".so", ".png", ".tsv"} or path.name in names)}


def side(args, name, selection, work):
    index = int(selection == "trial")
    pin = {"before": "b5df8260c", "after": "c6014b6e7"}.get(selection, PAIRS[name][index])
    root = materialize(args.repo, args.cache, pin)
    organization.protect(name, args.repo, root)
    os.environ["VIVE_STDLIB"] = str(root / "core/std")
    patch = HERE / "edits" / PATCHES[name][index]
    native = root / "core/.lake/build/bin/nativeC"
    targets = TARGETS[name]
    out = work / pin
    out.mkdir(parents=True)
    if selection == "after":
        moved = out / "checked-core.patch"
        moved.write_text(patch.read_text().replace("core/Vive/Values/", "core/Vive/Core/"))
        patch = moved
        targets = tuple(name.replace("Vive.Values.", "Vive.Core.") for name in targets)
    altered = [root / line[6:] for line in patch.read_text().splitlines() if line.startswith("+++ b/")]
    with (root / ".edit.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        started = clock()
        prepared = warm(root, targets, args.lake)
        if prepared.returncode:
            raise RuntimeError(prepared.stdout[-4000:])
        preparation = elapsed(started)
        (out / "prepare.log").write_text(prepared.stdout)
        result = dict(revision=(root / "revision").read_text().strip(), side=selection,
                      preparation=preparation, targets=targets, phases=[])
        if args.prepare:
            return result
        subprocess.run(["git", "apply", "--check", patch], cwd=root, check=True)
        intact = out / "intact"
        intact.mkdir()
        result["intact_client"] = CLIENTS[name](root, intact, args.cc, False)
        if args.check_only:
            return result
        baseline = products(intact)
        saved = {path: path.read_bytes() for path in altered}
        original_binary = out / "nativeC.intact"
        shutil.copyfile(native, original_binary)
        try:
            for phase in ("withdraw", "restore"):
                tick = clock()
                reverse = ["--reverse"] if phase == "restore" else []
                subprocess.run(["git", "apply", *reverse, patch], cwd=root, check=True)
                directory = out / phase
                built, lean_cpu = build(root, targets, args.lake, directory)
                compiler = elapsed(tick)
                client = CLIENTS[name](root, directory, args.cc, phase == "withdraw")
                end = elapsed(tick)
                observed = products(directory)
                differences = [key for key in baseline if not filecmp.cmp(baseline[key], observed[key], shallow=False)]
                if set(baseline) != set(observed) or (phase == "restore" and differences):
                    raise ValueError(f"{name}/{phase}: clients changed after restoration: {differences}")
                result["phases"].append(dict(phase=phase, edit_to_compiler=compiler, edit_to_client=end,
                                             rebuilt=built, sampled_lean_processes=lean_cpu, client=client,
                                             product_bytes={k: p.stat().st_size for k, p in observed.items()},
                                             changed_products=differences))
            if not filecmp.cmp(native, original_binary, shallow=False):
                raise ValueError(f"{pin}: restoring the edit did not reproduce nativeC")
            result["nativeC_restored"] = True
        finally:
            for path, data in saved.items():
                if path.read_bytes() != data:
                    path.write_bytes(data)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=PAIRS)
    parser.add_argument("--side", choices=("stock", "trial", "both", "before", "after", "unification"), default="trial")
    parser.add_argument("--cache", type=Path,
                        default=Path(os.environ.get("VIVE_DEV_LOOP_CACHE", tempfile.gettempdir() + "/vive-dev-loop")))
    parser.add_argument("--repo", type=Path, default=HERE.parents[3])
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare", action="store_true")
    mode.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    start = time.time_ns()
    with tempfile.TemporaryDirectory(prefix="vive-dev-loop-replay-") as temporary:
        work = args.artifacts or Path(temporary)
        selections = {"both": ("stock", "trial"), "unification": ("before", "after")}.get(args.side, (args.side,))
        if any(s in ("before", "after") for s in selections) and args.case not in ("png", "remaining"):
            parser.error("the PNG table and remaining-field guard are the edits shared by both selected issuers")
        rows = [side(args, args.case, selection, work) for selection in selections]
        result = dict(study="core-dev-loop-" + args.case, utc_start_ns=start, utc_end_ns=time.time_ns(),
                      cpu_affinity=sorted(os.sched_getaffinity(0)), lean_clock_ticks=os.sysconf("SC_CLK_TCK"),
                      check_only=args.check_only, prepare_only=args.prepare, subjects=rows)
        output = json.dumps(result, indent=2) + "\n"
        if args.report:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(output)
        else:
            print(output, end="")


if __name__ == "__main__":
    main()
