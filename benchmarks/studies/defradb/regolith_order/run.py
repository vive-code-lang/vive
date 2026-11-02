"""Replay the complete Regolith split-key operation or one of its two byte callers."""
import argparse
import errno
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval, orders as balanced_orders
from benchmarks.studies.defradb.regolith_order import products, tapes
from benchmarks.studies.defradb.regolith_order.issuers import HISTORY

TEST = "engine::internal_key::vive_original_comparison_replay::full_original_pairs"


def pinned_rust(explicit, version):
    if explicit:
        return Path(shutil.which(str(explicit)) or explicit).resolve()
    if shutil.which("rustup"):
        found = subprocess.run(["rustup", "which", "--toolchain", version, "rustc"], capture_output=True, text=True)
        if found.returncode == 0:
            return Path(found.stdout.strip()).resolve()
    present = shutil.which("rustc")
    if present and subprocess.check_output([present, "--version"], text=True).startswith("rustc " + version + " "):
        return Path(present).resolve()
    raise ValueError(f"install Rust {version} or specify its rustc path")


def bind(program, alias):
    temporary = alias.with_name("next-subject")
    temporary.unlink(missing_ok=True)
    try:
        os.link(program, temporary)
    except OSError as error:
        if error.errno != errno.EXDEV:
            raise
        shutil.copy2(program, temporary)
    os.replace(temporary, alias)


def observe(args, role, rep, program, symbol, tape, count, output):
    alias = output / "subject"
    bind(program, alias)
    profile = output / f"{rep}-{role}.callgrind"
    env = os.environ.copy()
    if args.receiver == "full" and role != "cpp":
        env["REGOLITH_FULL_KEY_TAPE"] = str(tape)
        operands = [alias, TEST, "--exact", "--nocapture", "--test-threads=1"]
    else:
        operands = [alias, tape]
    argv = operands
    if args.events == "instructions":
        gate = (["--demangle=no", "--collect-atstart=no", "--toggle-collect=" + symbol]
                if symbol else ["--instr-atstart=no"])
        argv = [args.valgrind, "--tool=callgrind", *gate, "--callgrind-out-file=" + str(profile), *operands]
    process = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    stdout, stderr = process.communicate()
    (output / f"{rep}-{role}.stdout").write_bytes(stdout)
    (output / f"{rep}-{role}.stderr").write_bytes(stderr)
    expected = (f"{count} full original comparator calls" if args.receiver == "full"
                else f"{count} exact original comparisons").encode()
    if process.returncode or expected not in stdout:
        raise ValueError(f"{role} failed its captured orders\n{stdout[-500:]!r}\n{stderr[-750:]!r}")
    row = {"role": role, "rep": rep, "pid": process.pid, "comparisons": count, "argv": list(map(str, argv))}
    if args.events == "instructions":
        text = profile.read_text()
        if int(re.search(r"^pid: (\d+)$", text, re.M)[1]) != process.pid:
            raise ValueError("Callgrind profile does not belong to the measured child")
        row["guest_Ir"] = int(re.search(r"^totals: (\d+)$", text, re.M)[1])
        row["original_Ir"] = next((item["guest_Ir"] for item in HISTORY["observations"]
                                  if item["receiver"] == args.receiver and item["role"] == role and item["rep"] == rep), None)
    if args.events == "elapsed":
        match = re.search(rb"^clock_ns (\d+)$", stderr, re.M)
        if not match or int(match[1]) <= 0:
            raise ValueError(f"{role} did not report the prepared comparison interval")
        row["ns"] = int(match[1])
    return row


def summarize_clocks(rows, roles, count):
    by_role = {role: [row["ns"] for row in rows if row["role"] == role] for role in roles}
    reference = next((role for role in ("after", "selected") if role in roles), roles[0])
    comparisons = {}
    for role in roles:
        if role != reference:
            ratios = [measured / baseline for measured, baseline in zip(by_role[reference], by_role[role])]
            comparisons[role] = {"median": statistics.median(ratios), "interval95": median_interval(ratios)}
    return {"reference": reference, "reference_over": comparisons,
            "ns_per_tape": {role: statistics.median(times) for role, times in by_role.items()},
            "ns_per_comparison": {role: statistics.median(times) / count for role, times in by_role.items()}}


def compare_text(args, role, symbolized, output):
    stripped, _ = products.product(args, "full", role, stripped=True, timed=args.events in ("prepare-clock", "elapsed"))
    images = {}
    for label, program in (("symbols", symbolized), ("stripped", stripped)):
        path = output / f"{role}-{label}.text"
        subprocess.run(["objcopy", "-O", "binary", "--only-section=.text", program, path], check=True)
        images[label] = path.read_bytes()
    if images["symbols"] != images["stripped"]:
        raise ValueError(f"{role} release and symbolized test images have different .text sections")
    return {"role": role, "text_bytes": len(images["symbols"]), "equal": True}


def run(args, output):
    output.mkdir(parents=True, exist_ok=True)
    fixture = tapes.grade(args.receiver)
    originals = [row for row in HISTORY["observations"] if row["receiver"] == args.receiver]
    report = {"receiver": args.receiver, "events": args.events, "frozen": args.frozen, "fixture": fixture,
              "original_marks": len(originals), "observations": [], "stripped_text": []}
    if args.events == "regrade":
        for role in products.ORIGINAL[args.receiver]:
            rows = [row for row in originals if row["role"] == role]
            if [row["rep"] for row in sorted(rows, key=lambda row: row["rep"])] != [0, 1] or len({row["guest_Ir"] for row in rows}) != 1:
                raise ValueError(f"original opposite orders disagree for {role}")
        report["observations"] = originals
    else:
        roles = args.role or (products.SHIPPING[args.receiver] if args.frozen else
                              products.ORIGINAL[args.receiver] if args.original else products.QUICK[args.receiver])
        allowed = products.SHIPPING[args.receiver] if args.frozen else products.ORIGINAL[args.receiver]
        if args.guards:
            if args.receiver != "borrowed":
                raise ValueError("the safe Rust load controls use the constituent Rust receiver")
            allowed = products.GUARDS
            roles = tuple(args.role or allowed)
        if any(role not in allowed for role in roles):
            raise ValueError(f"available roles for {args.receiver}: {', '.join(allowed)}")
        if args.receiver != "framed" and any(role != "cpp" for role in roles):
            args.rustc = pinned_rust(args.rustc, "1.95.0")
            args.cargo = args.cargo or args.rustc.with_name("cargo")
        if args.receiver == "framed" and "rust" in roles:
            args.control_rustc = pinned_rust(args.control_rustc, "1.97.1")
        tape = tapes.materialize(args.cache, args.receiver)
        timed = args.events in ("prepare-clock", "elapsed")
        subjects = {role: products.product(args, args.receiver, role, timed=timed) for role in roles}
        if args.stripped_control:
            report["stripped_text"] = [compare_text(args, role, exe, output) for role, (exe, _) in subjects.items()
                                      if args.receiver == "full" and role != "cpp"]
        if args.events not in ("prepare", "prepare-clock"):
            orders = (balanced_orders(roles, args.blocks, random.Random(args.seed)) if timed
                      else (roles, tuple(reversed(roles))) if args.original else (roles,))
            for rep, order in enumerate(orders):
                for role in order:
                    exe, symbol = subjects[role]
                    report["observations"].append(observe(args, role, rep, exe, symbol, tape, fixture["rows"], output))
        if args.events == "elapsed":
            report["elapsed"] = {"seed": args.seed, "blocks": args.blocks,
                                 **summarize_clocks(report["observations"], roles, fixture["rows"])}
        report["products"] = {role: str(exe) for role, (exe, _) in subjects.items()}
    (output / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{args.receiver}: {fixture['rows']} exact captured orders, {len(report['observations'])} {args.events} observations")
    for row in report["observations"]:
        if "guest_Ir" in row:
            print(f"  {row['role']}  {row['guest_Ir']:,} guest Ir")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receiver", required=True, choices=products.ORIGINAL)
    parser.add_argument("--events", choices=("instructions", "elapsed", "check", "prepare", "prepare-clock", "regrade"), default="instructions")
    parser.add_argument("--original", action="store_true", help="run every source treatment in both process orders")
    parser.add_argument("--frozen", action="store_true", help="compare the two frozen Core emitters and matched controls")
    parser.add_argument("--stripped-control", action="store_true", help="also rebuild whole-crate release images and compare .text")
    parser.add_argument("--guards", action="store_true", help="cross the two frozen safe Rust load forms on the constituent tape")
    parser.add_argument("--role", action="append")
    parser.add_argument("--blocks", type=int, default=12, help="balanced elapsed blocks")
    parser.add_argument("--seed", type=int, default=20261102, help="elapsed order seed")
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-regolith-order")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--regolith-repo", type=Path, help="Git checkout containing the pinned Regolith crate")
    parser.add_argument("--defra-repo", type=Path, help="Git checkout containing Rust DefraDB 76e33a06")
    parser.add_argument("--cargo-home", type=Path)
    parser.add_argument("--cargo-target-base", type=Path, help="seed new crate builds from prepared release dependencies")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", type=Path, help="Rust 1.95 compiler for the production crate and safe Rust callers")
    parser.add_argument("--control-rustc", type=Path, help="Rust 1.97.1 compiler for the C-frame byte-order control")
    parser.add_argument("--cargo", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    if args.artifacts:
        run(args, args.artifacts.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-regolith-key-") as temp:
            run(args, Path(temp))


if __name__ == "__main__":
    main()
