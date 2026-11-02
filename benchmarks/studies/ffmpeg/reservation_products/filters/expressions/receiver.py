#!/usr/bin/env python3
"""Grade the complete native output, then count the historical FFmpeg callback."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fnmatch import fnmatchcase
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
FAMILIES = {
    "parser": ("precedence", "missing"),
    "bitwise": ("magnitude-integer", "magnitude-out_of_range"),
    "integrals": ("31x17-integral",),
    "sampling": ("31x17-reflected",),
    "output": ("31x17-gray16le-fraction",),
    "frame": ("31x17-nested",),
    "pixels": ("31x17-fraction",),
    "alpha": ("31x17-gbrap12le-geq_init-default", "31x17-gbrap12le-geq_filter_frame-default"),
}
ROOT = HERE.parents[5]
FATE = "https://fate-suite.ffmpeg.org/r210/r210.avi"


def read_data(name):
    with gzip.open(HERE / name, "rt") as stream:
        return json.load(stream)


def identity(row):
    return "/".join(row[k] for k in ("family", "origin", "role", "shape", "marker"))


def source_film(cache, supplied):
    if supplied:
        return supplied.resolve()
    target = cache / "historical/samples/r210/r210.avi"
    if not target.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=target.parent) as download:
            urlretrieve(FATE, download.name)
            target.write_bytes(Path(download.name).read_bytes())
    return target


def compare_guest(row, normal, instrumented):
    if normal == instrumented:
        return 0, 0
    family = row["family"]
    if family not in ("parser", "bitwise"):
        raise ValueError(f"{identity(row)} emitted different media under Callgrind")
    flags, values = 0, 0
    for actual, expected in zip(instrumented.splitlines(), normal.splitlines(), strict=True):
        if actual == expected:
            continue
        a, e = actual.split(), expected.split()
        if family == "parser":
            if a[:3] != e[:3] or a[0] != b"evaluation" or a[4:] != e[4:]:
                raise ValueError(f"{identity(row)} evaluation changed under Callgrind")
        else:
            if a[:4] != e[:4]:
                raise ValueError(f"{identity(row)} evaluation order changed under Callgrind")
            values += int(a[4] != e[4])
        flags += 1
    if values != row.get("historical_guest_value_differences", 0):
        raise ValueError(f"{identity(row)} has {values} different guest values")
    return flags, values


def execute(row, index, root, work, film, oracles, check_only):
    executable = root / row["origin"] / row["role"] / (
        "actor" if row["family"] in ("parser", "bitwise") else "ffmpeg")
    source = film if row.get("input") == "r210" else work / row.get("input", "")
    argv = [executable, *(str(source) if a == "{input}" else a for a in row["argv"])]
    stdin = (row["stdin"] * row["repetitions"]).encode() if "stdin" in row else None
    normal = subprocess.run(argv, input=stdin, capture_output=True, check=True).stdout
    if "expected" in row and normal != (work / "expected" / row["expected"]).read_bytes():
        raise ValueError(f"{identity(row)} differs from the recorded pixel bytes")
    expected = oracles[identity(row)]
    actual = hashlib.sha256(normal).hexdigest()
    if len(normal) != expected["bytes"] or actual != expected["sha256"]:
        raise ValueError(f"{identity(row)} normal output differs from {expected['oracle']}: "
                         f"{len(normal)} bytes, {actual}, expected {expected['bytes']} bytes, {expected['sha256']}")
    result = {k: row[k] for k in ("family", "origin", "role", "shape", "marker", "original_ir")}
    result["output_bytes"] = len(normal)
    result["oracle"] = expected["oracle"]
    if check_only:
        return result
    trace = work / f"callgrind.{index}"
    counted = subprocess.run(["valgrind", "--tool=callgrind", "--collect-atstart=no",
                              "--toggle-collect=" + row["marker"], "--callgrind-out-file=" + str(trace),
                              *argv], input=stdin, capture_output=True, check=True)
    flags, values = compare_guest(row, normal, counted.stdout)
    with trace.open() as stream:
        total = next(int(l.split()[1]) for l in stream if l.startswith("totals:"))
    if total == 0:
        raise ValueError(f"{identity(row)} marked zero guest instructions in {executable}")
    result.update(guest_instructions=total, differing_guest_rows=flags, differing_guest_values=values)
    return result


def select(args, all_rows):
    rows = [row for row in all_rows if row["family"] == args.family and not row.get("inactive_marker")]
    origins = args.origin or (["git", "official"] if args.all else ["git"])
    patterns = args.shape or (() if args.all else FAMILIES[args.family])
    return [r for r in rows if r["origin"] in origins and
            (not args.arm or r["role"] in args.arm) and
            (not patterns or any(fnmatchcase(r["shape"], p) for p in patterns))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=FAMILIES)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_FFMPEG_CACHE", ROOT / ".research-cache/ffmpeg")))
    parser.add_argument("--products", type=Path, help="directory containing the git/ and official/ products")
    parser.add_argument("--r210", type=Path, help="existing FATE r210/r210.avi")
    parser.add_argument("--origin", choices=("official", "git"), action="append")
    parser.add_argument("--shape", action="append", help="exact or shell-style shape pattern")
    parser.add_argument("--arm", action="append", help="source role shown by --list")
    parser.add_argument("--all", action="store_true", help="all active original marks on both source distributions")
    parser.add_argument("--list", action="store_true", help="list the complete selectable corpus")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--workers", type=int, default=1, help="parallel independent guest counters")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    all_rows = read_data("originals.json.gz")
    historical = [r for r in all_rows if r["family"] == args.family]
    if args.list:
        for row in historical:
            print(identity(row), row["original_ir"], "inactive" if row.get("inactive_marker") else "")
        return
    rows = select(args, all_rows)
    if not rows:
        parser.error("no original marks match this selection; see --list")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    root = (args.products or args.cache / "historical/reservation-products/expressions").resolve()
    film = source_film(args.cache.resolve(), args.r210) if any(r.get("input") == "r210" for r in rows) else None
    oracles = read_data("oracles.json.gz")
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-expressions-") as temporary:
        work = Path(temporary)
        with tarfile.open(HERE / "inputs.tar.gz") as inputs:
            inputs.extractall(work, filter="data")
        if args.family == "output":
            with tarfile.open(HERE / "expected.tar.gz") as expected:
                expected.extractall(work / "expected", filter="data")
        def observe(item):
            index, row = item
            return execute(row, index, root, work, film, oracles, args.check_only)
        with ThreadPoolExecutor(max_workers=args.workers) as workers:
            observations = list(workers.map(observe, enumerate(rows)))
    report = {"family": args.family, "historical_rows": len(historical),
              "historical_inactive_marks": sum(bool(r.get("inactive_marker")) for r in historical),
              "qualified": len(observations), "rows": observations}
    result = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(result)
    print(result, end="")


def jobs(study, products, work):
    from model import Job
    name = "marked-parser-precedence"
    command = [sys.executable, HERE / "receiver.py", "parser", "--cache", products.cache,
               "--origin", "git", "--shape", "precedence"]
    def grade(path):
        return json.loads(path.read_text())["qualified"]
    def counter(path):
        rows = json.loads(path.read_text())["rows"]
        return {"guest_instructions": {r["role"]: r["guest_instructions"] for r in rows}}
    return [Job(name, {"registered": command}, grade, 1, "registered parse per role",
                inner_timer=counter, qualification={"registered": [*command, "--check-only"]})]


if __name__ == "__main__":
    main()
