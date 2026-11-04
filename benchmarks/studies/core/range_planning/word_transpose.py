"""Compare native transpose lowerings with legal scalar tile widths."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import shutil
import subprocess

from benchmarks.studies.core.range_planning.tiles import load_batch, sample_tiles, source

# Rows, columns and padding in the input pitch. Keep diagnostics separate
# from the new dimensions, pitches and low-work controls used for validation.
DIAGNOSTIC = [(320, 48, 12), (192, 160, 0), (7, 5, 2)]
FRESH = [(32,245,13), (39,216,2), (56,72,0), (70,119,7), (81,53,8),
         (104,80,11), (117,145,1), (128,112,16), (144,95,9), (193,130,3),
         (208,67,4), (231,96,15), (256,37,5), (288,56,8), (351,47,17),
         (73,337,12), (1,13,4), (2,9,5), (5,7,3), (9,11,1), (15,21,5),
         (27,18,7), (249,141,7), (505,89,7), (384,81,0), (123,197,5),
         (250,143,7), (3,257,2), (257,3,4)]


def cases(manifest):
    if manifest:
        rows = json.loads(manifest.read_text())
        return [(r["group"], (r["rows"], r["cols"], r["pad"], r["element"])) for r in rows]
    return [(group, (*shape, 8)) for group, shapes in (("diagnostic", DIAGNOSTIC), ("fresh", FRESH))
            for shape in shapes]


def case_path(folder, shape, manifest):
    return folder / "-".join(map(str, shape if manifest else shape[:3]))


def prepare(folder, before, after, manifest=None):
    for name, sdk in (("before", before), ("after", after)):
        shutil.copytree(sdk / "runtime", folder / name / "include", dirs_exist_ok=True)
    for _, shape in cases(manifest):
        rows, cols, pad, size = shape
        case = case_path(folder, shape, manifest)
        case.mkdir(parents=True, exist_ok=True)
        src = case / "permute.vive"
        src.write_text(source(rows, cols, pad, size))
        for arm in ("before", "after", "2", "4", "8", "16"):
            sdk = before if arm == "before" else after
            env = dict(os.environ)
            env.pop("VIVE_LOOP_PROFILE", None)
            if arm.isdigit():
                profile = case / "price.tsv"
                profile.write_text(f"transpose\tpermute\tc\t{size}\t{arm}\t1024\n")
                env["VIVE_LOOP_PROFILE"] = str(profile.resolve())
            unit = subprocess.check_output([sdk / ".lake/build/bin/nativeC", "export", src,
                                            "permute", "vive_permute"], env=env, text=True)
            path = case / f"{arm}.c"
            if arm.isdigit() and f"aff_row_start + {arm};" not in unit:
                path.unlink(missing_ok=True)
            else:
                path.write_text(unit)


def measure(folder, cc, flags, jobs, cpu, seed, blocks, report, manifest=None):
    subjects = cases(manifest)
    def compile_shape(shape):
        case = case_path(folder, shape, manifest)
        return {file.stem: load_batch(file, folder / ("before" if file.stem == "before" else "after") /
                                      "include", cc, flags) for file in sorted(case.glob("*.c"))}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        functions = list(pool.map(compile_shape, (shape for _, shape in subjects)))
    if cpu is not None:
        os.sched_setaffinity(0, {cpu})
    rng = random.Random(seed)
    results = [dict(group=group, **sample_tiles(*shape, arms, blocks, rng))
               for (group, shape), arms in zip(subjects, functions)]
    report.write_text(json.dumps(dict(seed=seed, results=results), separators=(",", ":")) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    prep = commands.add_parser("prepare")
    prep.add_argument("folder", type=Path)
    prep.add_argument("before", type=Path, help="built Core SDK")
    prep.add_argument("after", type=Path)
    run = commands.add_parser("measure")
    run.add_argument("folder", type=Path)
    run.add_argument("report", type=Path)
    run.add_argument("--cc", default="clang")
    run.add_argument("--flag", action="append", default=[])
    run.add_argument("--jobs", type=int, default=4)
    run.add_argument("--cpu", type=int)
    run.add_argument("--seed", type=int, default=431)
    run.add_argument("--blocks", type=int, default=17)
    for command in (prep, run):
        command.add_argument("--cases", type=Path, help="JSON rectangles with group, rows, cols, pad and element bytes")
    args = cli.parse_args()
    if args.action == "prepare":
        prepare(args.folder, args.before, args.after, args.cases)
    else:
        measure(args.folder, args.cc, args.flag, args.jobs, args.cpu, args.seed, args.blocks, args.report, args.cases)
