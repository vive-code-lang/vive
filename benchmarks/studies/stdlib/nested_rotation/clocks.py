"""Collect paired inner-region wall times using the same checked operands and Rust result oracle."""
import os
from pathlib import Path
import random
import subprocess
import tempfile

from benchmarks.measure import orders, summarize
from benchmarks.studies.stdlib.child_clock import busy
from benchmarks.studies.stdlib.text_program import direct_programs
from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIELDS = ("n", "outer", "amount", "right", "boxed")


def link(args, role, product, inputs):
    target = args.cache / "clocks" / role
    with issuer_lock(target):
        if not (target / "client").is_file():
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                stage = Path(tmp)
                marker = stage / "marker.o"
                subprocess.run([args.cc, "-O3", "-I", ROOT / "benchmarks/native", "-c",
                                ROOT / "benchmarks/cases/stdlib/slices/std_slice_common/clock.c", "-o", marker], check=True)
                names = ("words.o", "boxes.o") if role == "cpp" else ("rotate_words.o", "rotate_boxes.o")
                subprocess.run(["ar", "rcs", stage / "librotation.a", *(product.parent / n for n in names), marker], check=True)
                extra = ["-Clink-arg=-lstdc++"] if role == "cpp" else []
                subprocess.run([args.rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + args.cc,
                                HERE / "clock.rs", "-L", "native=" + str(stage), "-l", "static=rotation",
                                *extra, "-o", stage / "client"], check=True,
                               env=os.environ | {"VIVE_ROTATION_CLIENT": str(inputs / "rotation_meter.rs")})
                stage.rename(target)
    return target / "client"


def measure(args, original, programs, inputs, output):
    subjects = {role: link(args, role, product, inputs) for role, product in programs.items() if role != "rust"}
    subjects["rust"] = subjects["after"]
    rows = list(original["rows"])
    if not args.full:
        rows = [r for r in rows if r["outer"] and
                (r["amount"] == 1 or (2 * r["amount"] == r["n"] - r["outer"] and r["right"] == 0))]
    rng = random.Random(args.seed)
    rng.shuffle(rows)
    raw = output / "raw"
    raw.mkdir(exist_ok=True)
    results = []
    with tempfile.TemporaryDirectory(prefix="rot-", dir="/tmp") as folder:
        if args.placement == "original":
            subjects = direct_programs(Path(folder), {r: (p, original["argv0_bytes"]) for r, p in subjects.items()})
        for row in rows:
            operands = [str(row[k]) for k in FIELDS]
            roles = ["before", "after", "cpp", "rust"]
            if row["amount"] * 2 == row["n"] - row["outer"]:
                roles.append("half-swap")
            blocks = []
            for block, order in enumerate(orders(roles, args.blocks, rng)):
                times = {}
                before = busy(args.sibling)
                for role in order:
                    arm = "rust" if role == "rust" else "vive"
                    proc = subprocess.run([subjects[role], arm, *operands, str(args.calls)], capture_output=True, check=True)
                    name = "-".join([*operands, str(block), role])
                    (raw / (name + ".stdout")).write_bytes(proc.stdout)
                    (raw / (name + ".stderr")).write_bytes(proc.stderr)
                    if proc.stdout != row["actors"][arm]["stdout"].encode() * (1 + args.calls):
                        raise ValueError(f"{name} returned a different rotation digest")
                    times[role] = int(proc.stderr)
                after = busy(args.sibling)
                blocks.append({"order": order, "ns": times, "sibling_ticks": after - before if before is not None else None})
            quiet = [b for b in blocks if not b["sibling_ticks"]]
            results.append({**{k: row[k] for k in FIELDS}, "blocks": blocks,
                            "quiet_blocks": len(quiet), **summarize(quiet, roles, args.calls, 1)})
    return {"mode": "elapsed", "seed": args.seed, "calls_per_child": args.calls, "blocks": args.blocks,
            "cpu": args.cpu, "sibling": args.sibling, "placement": args.placement, "rows": results}
