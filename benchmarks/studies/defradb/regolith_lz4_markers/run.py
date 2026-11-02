#!/usr/bin/env python3
"""Measure complete Rust decompression of the captured Regolith block tape."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.regolith_lz4_markers.prepare import example

PANELS = {"overlap": "28535", "bounded": "28865", "prefix": "29009", "composed": "29593"}
QUICK = {"overlap": ("stock", "held-clang-18", "new-clang-18"),
         "bounded": ("stock", "public", "joined"),
         "prefix": ("stock", "f13-full-zero", "prefix-f13", "prefix-f13-spare"),
         "composed": ("stock", "public", "joined")}
WITNESS = "30 original Regolith LZ4 blocks, 240085 decoded bytes"
ORIGINAL = json.loads((HERE / "original.json").read_bytes())


def treatment(panel, role, args):
    if role == "stock":
        return ("stock", None, args.cc)
    if role in ("before", "after", "cpp", "rust"):
        return ("vive" if panel == "prefix" else "full", role, args.cc)
    if panel == "overlap":
        tag, tool = role.split("-", 1)
        return ("full", "held" if tag == "held" else "periodic",
                args.cc if tool == "clang-18" else args.gcc)
    if panel == "prefix":
        variants = {"public-full-zero": ("full", "public"), "f13-full-zero": ("full", "joined"),
                    "prefix-scalar": ("scalar", None), "prefix-push": ("push", None),
                    "prefix-doubling": ("doubling", None), "prefix-f13": ("vive", "joined"),
                    "prefix-f13-spare": ("spare", "joined")}
        return (*variants[role], args.cc)
    tag = {"e43": "held", "f748": "periodic", "public": "public",
           "joined": "composed" if panel == "composed" else "joined"}[role]
    return ("full", tag, args.cc)


def trace(path):
    data = path.read_text()
    if "events: Ir\n" not in data:
        raise RuntimeError(f"missing guest instruction event in {path}")
    return int(re.search(r"^pid: (\d+)$", data, re.M)[1]), int(re.search(r"^totals: (\d+)$", data, re.M)[1])


def schedule(panel, profile):
    if profile == "controls":
        return [(role, 0) for role in ("before", "after", "cpp", "rust")]
    rows = ORIGINAL[PANELS[panel]]
    if profile == "quick":
        return [(role, 0) for role in QUICK[panel]]
    return [(row["role"], row["order"]) for row in rows]


def original_arguments(post):
    with tarfile.open(HERE / "original-marks.tar.gz") as packet:
        result = {}
        for row in ORIGINAL[post]:
            lines = packet.extractfile(row["member"])
            _, program, tape, _ = next(line for line in lines if line.startswith(b"cmd:")).split()
            result[row["role"]] = (program, tape)
    return result


def linked_argument(directory, original, target):
    name = os.path.basename(original)
    padding = len(original) - len(os.fsencode(directory)) - len(name) - 2
    parent = directory / ("p" * padding)
    parent.mkdir(exist_ok=True)
    link = parent / os.fsdecode(name)
    link.unlink(missing_ok=True)
    link.symlink_to(target)
    return str(link)


def run_panel(args, panel, out):
    post = PANELS[panel]
    out.mkdir(parents=True, exist_ok=True)
    if args.profile == "recorded":
        with tarfile.open(HERE / "original-marks.tar.gz") as packet:
            for row in ORIGINAL[post]:
                packet.extract(row["member"], out, filter="data")
                pid, count = trace(out / row["member"])
                if (pid, count) != (row["pid"], row["instructions"]):
                    raise RuntimeError(f"recorded process mismatch in {row['member']}")
        return dict(panel=panel, post=post, profile="recorded", rows=ORIGINAL[post])
    order = schedule(panel, args.profile)
    programs, neighbors = {}, []
    for role in dict.fromkeys(role for role, _ in order):
        program, inputs = example(args, *treatment(panel, role, args))
        programs[role] = program
        result = out / (role + "-neighbors.bin")
        with result.open("wb") as output:
            subprocess.run([program, inputs / "tape", "neighbors"], stdout=output, check=True)
        if result.read_bytes() != (inputs / "stock-neighbors.bin").read_bytes():
            raise RuntimeError(f"changed decoded bytes or error response in {role}")
        neighbors.append(dict(role=role, complete_responses=210, response_bytes=result.stat().st_size))
    operands = original_arguments(post)
    control = {"overlap": "held-clang-18", "bounded": "public", "prefix": "prefix-f13", "composed": "public"}
    rows = []
    with tempfile.TemporaryDirectory(prefix="rgl-", dir="/tmp") as temporary:
        directory = Path(temporary)
        for role, repeat in order:
            source_program, source_tape = operands.get(role, operands[control[panel]])
            image = linked_argument(directory, source_program, programs[role])
            tape = linked_argument(directory, source_tape, inputs / "tape")
            raw = out / f"{role}.{repeat}.cg"
            argv = ["valgrind", "--tool=callgrind", "--instr-atstart=no",
                    "--callgrind-out-file=" + str(raw), image, tape, "valid"]
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            stdout, stderr = proc.communicate()
            pid, count = trace(raw)
            if proc.returncode or stdout.strip() != WITNESS or proc.pid != pid:
                raise RuntimeError((role, repeat, stdout, stderr))
            rows.append(dict(role=role, order=repeat, pid=pid, instructions=count, argv=argv,
                             program=str(programs[role]), stdout=stdout.strip(), status=proc.returncode))
    return dict(panel=panel, post=post, profile=args.profile, rows=rows, neighbors=neighbors)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("panel", choices=(*PANELS, "all"))
    p.add_argument("--profile", choices=("quick", "original", "reissue", "controls", "recorded"), default="quick")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--regolith", type=Path, help="Git source containing Regolith 3c360708")
    p.add_argument("--defra", type=Path, help="Git source containing DefraDB 76e33a06")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--cargo-home", type=Path)
    p.add_argument("--cargo-target", type=Path)
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--gcc", default="gcc-13")
    p.add_argument("--lake", default="lake")
    p.add_argument("--offline", action="store_true")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--cpu", type=int)
    p.add_argument("--core", action="append", default=[], metavar="PIN=CORE")
    args = p.parse_args()
    args.cores = {k: Path(v).resolve() for k,v in (s.split("=",1) for s in args.core)}
    args.cache = args.cache.resolve()
    args.reissue = args.profile == "reissue"
    if args.cpu is not None and args.profile != "recorded":
        os.sched_setaffinity(0, {args.cpu})
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix="vive-regolith-blocks-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    panels = list(PANELS) if args.panel == "all" else [args.panel]
    result = dict(input_blocks=30, compressed_bytes=9797, decoded_bytes=240085,
                  panels=[run_panel(args, panel, out / panel) for panel in panels])
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
