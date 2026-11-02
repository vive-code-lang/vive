"""Replay the original four-role word and generic clone-cursor instruction grids."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import FLAGS, ROOT, body, controls, issuer, source, verify
from instructions import count_join
from model import PINS, SHAPES
from benchmarks.toolchain_sources import issuer_lock

HISTORICAL = {"pre-bulk": ("previous", PINS["previous"], PINS["previous"],
                           "003b8bebb:core/bench/slice-join/results/instructions.tsv"),
              "bulk": ("initial", PINS["initial"], PINS["initial_issuer"],
                       "290f9dade:core/bench/slice-join/results/bulk-instructions.tsv")}
TRANSITIONS = {
    "first-bulk": ("initial", PINS["initial_issuer"], PINS["initial_issuer"], HERE / "observations/first-bulk.tsv"),
    "empty-fast-path": ("initial", "93f4907a9300c01141b6712cca6f29b0fdf57b41", PINS["initial_issuer"],
                        HERE / "observations/empty-fast-path.tsv"),
}
SOURCES = HISTORICAL | TRANSITIONS
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
ROLES = ("word", "generic", "rust", "cpp")


def programs(args, stage):
    folder = args.cache / "programs" / stage
    with issuer_lock(folder):
        manifest = folder / "build.json"
        if manifest.is_file():
            return json.loads(manifest.read_text())
        folder.mkdir(parents=True, exist_ok=True)
        if stage in SOURCES:
            role, fixture, revision, _ = SOURCES[stage]
            core = source(args, fixture)
            compiler, runtime = issuer(args, role, revision)
            library = core / "std"
        else:
            fixture, revision = PINS["initial"], FROZEN[stage]
            core = source(args, fixture)
            compiler, runtime = issuer(args, stage, revision)
            library = runtime.parent / "std"
        bench = core / "bench/slice-join"
        build_args = argparse.Namespace(**(vars(args) | {"build": folder}))
        objects = controls(build_args, bench)
        for role in ("word", "generic"):
            objects[role] = body(build_args, role, core, compiler, runtime,
                                 generic=role == "generic", library=library)
        clock = folder / "clock.o"
        subprocess.run([args.cc, *FLAGS, "-std=c11", "-c", bench / "cost.c", "-o", clock], check=True)
        result = {"fixture": fixture, "issuer": revision, "products": {}}
        for role in ROLES:
            exe = folder / role / "clock"
            subprocess.run([args.cxx, *FLAGS, clock, objects[role], "-lm", "-ldl", "-pthread",
                            "-o", exe], check=True)
            result["products"][role] = {"executable": str(exe), "checks": verify(exe)}
        manifest.write_text(json.dumps(result, indent=2) + "\n")
        return result


def recorded(stage):
    table = SOURCES[stage][3]
    rows = (table.read_text() if isinstance(table, Path) else
            subprocess.check_output(["git", "-C", ROOT, "show", table], text=True))
    return {(r["role"], r["shape"]): (int(r["digest"]), int(r["region_Ir"]))
            for r in csv.DictReader(io.StringIO(rows), delimiter="\t")}


def measure(job):
    directory, stage, role, case, shape, program = job
    raw = directory / f"{role}-{stage}-{case}.out"
    observed, count = count_join(program, shape, raw)
    return dict(stage=stage, role=role, case=case, shape=shape, digest=observed,
                guest_Ir=count, raw=str(raw.relative_to(directory.parent)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=("historical", "transitions", "frozen"), default="historical")
    parser.add_argument("--original", action="store_true", help="all seven original input sizes")
    parser.add_argument("--case", action="append", choices=SHAPES)
    parser.add_argument("--sources", type=Path, help="prepared public trees named by eight-character revision")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-join-marked-grids")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake")
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.issuers = {role: Path(path).resolve() for role, path in (p.split("=", 1) for p in args.issuer)}
    stages = {"historical": HISTORICAL, "transitions": TRANSITIONS, "frozen": FROZEN}[args.edition]
    built = {stage: programs(args, stage) for stage in stages}
    if args.prepare_only:
        print(args.cache / "programs")
        return
    output = args.artifacts or Path(tempfile.mkdtemp(prefix=args.edition + "-", dir=args.cache))
    raw = output / "callgrind"
    raw.mkdir(parents=True, exist_ok=True)
    cases = args.case or (SHAPES if args.original else ("short-rows", "medium-rows"))
    jobs = [(raw, stage, role, case, SHAPES[case][int(args.original)], built[stage]["products"][role]["executable"])
            for stage in stages for role in ROLES for case in cases]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(measure, jobs))
    if args.edition != "frozen" and args.original:
        tables = {stage: recorded(stage) for stage in stages}
        for row in rows:
            expected_digest, expected_ir = tables[row["stage"]][row["role"], row["case"]]
            if row["digest"] != expected_digest:
                raise ValueError(f"original producer digest differs for {row['raw']}")
            row["recorded_Ir"] = expected_ir
    report = {"study": "stdlib-word-generic-join-instructions", "edition": args.edition,
              "original_shapes": args.original, "marker": "join_work", "calls": 1, "LD_BIND_NOW": "1",
              "builds": built, "observations": rows}
    destination = output / "result.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(rows)} marked joins; {destination}")


if __name__ == "__main__":
    main()
