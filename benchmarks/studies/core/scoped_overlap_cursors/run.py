"""Count guest instructions inside 32 checked overlapping copies, with complete frame verification."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.scoped_copy_observers.run import dump_header
from benchmarks.studies.core.scoped_overlap_cursors.products import ORIGINAL, mutable_program, periodic_program


def measure(row, image, folder):
    folder.mkdir(parents=True, exist_ok=True)
    profile = folder / "copy.callgrind"
    argv = ["valgrind", "--tool=callgrind", "--collect-atstart=no", "--log-file=" + str(folder / "valgrind.log"),
            "--callgrind-out-file=" + str(profile), image, str(row["n"]), str(row["distance"])]
    with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as p:
        stdout, stderr = p.communicate()
        if p.returncode or stderr or stdout != "32 complete frames\n":
            raise ValueError((row["role"], p.returncode, stdout, stderr))
    pid, guest, _ = dump_header(profile, False)
    if pid != p.pid:
        raise ValueError("marked copy tape does not belong to the launched child")
    return {"role": row["role"], "bytes": row["n"], "distance": row["distance"], "repeat": row.get("repeat"),
            "frames": row["frames"], "pid": pid, "argv": list(map(str, argv)), "image_inode": image.stat().st_ino,
            "stdout": stdout, "guest_ir": guest, "ir_per_frame": guest / row["frames"],
            "original_guest_ir": row["ir"], "matches_original_ir": guest == row["ir"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("periodic", "mutable"))
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/scoped-copy-observers")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--compiler", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--rustc", type=Path)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--jobs", type=int)
    args = parser.parse_args()
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    rows = ORIGINAL[args.family]
    if args.history:
        if args.artifacts:
            args.artifacts.mkdir(parents=True, exist_ok=True)
            (args.artifacts / "original.json").write_text(json.dumps(rows, indent=2) + "\n")
        print(json.dumps({"original_processes": len(rows), "complete_frames": sum(r["frames"] for r in rows)}))
        return
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    args.compilers = {role: Path(p).resolve() for role, p in (v.split("=", 1) for v in args.compiler)}
    selected = rows if args.full else [r for r in rows if (r["n"], r["distance"], r.get("repeat", 0)) == (8192, 15, 0)]
    affinity = sorted(os.sched_getaffinity(0))
    workers = min(args.jobs or (1 if args.full else 4), len(affinity))
    with tempfile.TemporaryDirectory(prefix="vive-scoped-overlap-") as temporary:
        output = (args.artifacts or Path(temporary)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        if args.family == "periodic":
            def run(item):
                index, row = item
                return measure(row, periodic_program(args, row["role"]), output / f"{index:04d}")
            with ThreadPoolExecutor(max_workers=workers) as pool:
                observed = list(pool.map(run, enumerate(selected)))
        else:
            workers = 1
            images = {role: mutable_program(args, role) for role in dict.fromkeys(r["role"] for r in selected)}
            parent = args.cache / "scoped-overlap/programs"
            with tempfile.TemporaryDirectory(prefix="mutable-subject-", dir=parent) as lane:
                subject = Path(lane) / "subject"
                observed = []
                for index, row in enumerate(selected):
                    subject.unlink(missing_ok=True)
                    os.link(images[row["role"]], subject)
                    observed.append(measure(row, subject, output / f"{index:04d}"))
        result = {"family": args.family, "scope": "full" if args.full else "bounded", "affinity": affinity,
                  "workers": workers, "rows": observed}
        (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({"profiled_native_processes": len(observed), "verified_complete_frames": sum(r["frames"] for r in observed),
                          "original_instruction_matches": sum(r["matches_original_ir"] for r in observed)}))


if __name__ == "__main__":
    main()
