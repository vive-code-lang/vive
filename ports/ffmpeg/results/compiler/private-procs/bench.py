"""Measure accepted Values checks/exports and the new joined media command separately."""
import argparse
from datetime import datetime, timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import subprocess
import time
import csv

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PARENT = "96ea31c750120416e6613cf03032dc5e7f2fca1e"
FIRST = "fd81f5b02fef3a5db15748f1612365a416aa9b8a"
TOOLS = ("vive", "nativeC")
SEED = 20261030


def fixture_text(nodes):
    # A complete binary call tree with unique private names. Every node is
    # reachable, and check work is independent of executing the tree.
    lines = ["import storage"]
    for i in range(nodes):
        lines.append(f"private proc task{i:04d} in x:word ok = err =")
        if 2 * i + 2 < nodes:
            for child in (2 * i + 1, 2 * i + 2):
                lines.append(f"  call task{child:04d} x ?")
        else:
            lines.append(f"  add x x {i}")
        lines.extend(("  return ok", "end"))
    lines += ["proc tree in x:word result?:word ok = result err =", "  call task0000 x ?",
              "  add result x 0", "  return ok", "end"]
    return "\n".join(lines) + "\n"


def jobs(stage, scratch):
    media = stage / "ports/ffmpeg"
    table = (
        ("transcode", media / "transcode/driver.vive", "transcode", [media / "transcode/media.vive"]),
        ("encode", media / "encode/driver.vive", "encode_mpeg4", [media / "encode/codec.vive"]),
        ("collections", stage / "core/bench/owned-collections/conformance.vive", "full_collision", []),
        ("joined", stage / "fixture/joined.vive", "combined", [media / "transcode/media.vive", media / "encode/codec.vive"]),
    )
    cases = {}
    for name, source, entry, grants in table:
        flags = [arg for grant in grants for arg in ("--trust-foreign-module", str(grant))]
        cases[name + "/check"] = ("vive", ["check", str(source)])
        cases[name + "/export"] = ("nativeC", ["export", str(source), entry, "vive_" + entry, *flags])
    scratch.mkdir(parents=True, exist_ok=True)
    tiny = scratch / "tiny.vive"
    tiny.write_text("import storage\nproc tiny in result?:word ok result err -\n  set result 0\n  return ok\nend\n")
    cases["tiny/check"] = ("vive", ["check", str(tiny)])
    cases["tiny/export"] = ("nativeC", ["export", str(tiny), "tiny", "vive_tiny"])
    for n in (127, 511, 1023):
        path = scratch / f"tree-{n}.vive"
        path.write_text(fixture_text(n))
        cases[f"tree-{n}/check"] = ("vive", ["check", str(path)])
    return cases


def run(bins, arm, job, **kwargs):
    tool, args = job
    return subprocess.run([bins[arm] / tool, *args], stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, **kwargs)


def qualify(bins, cases):
    receipts = {}
    for name, job in cases.items():
        out = {arm: run(bins, arm, job, stdout=subprocess.PIPE) for arm in bins}
        accepted = [arm for arm in bins if not (name.startswith("joined/") and arm == "baseline")]
        for arm in accepted:
            if out[arm].returncode:
                raise ValueError(f"{name} {arm}: {out[arm].stderr.decode(errors='replace')}")
            assert out[arm].stdout == out["candidate"].stdout, f"{name}: {arm} output differs"
        row = {"stdout_bytes": len(out["candidate"].stdout)}
        if name.endswith("/check"):
            row["checker_output"] = out["candidate"].stdout.decode().strip()
        if name.startswith("joined/"):
            assert out["baseline"].returncode == 1 and b"duplicate procedure 'raw_input'" in out["baseline"].stderr
            row["baseline_error"] = out["baseline"].stderr.decode().strip()
            if len(accepted) > 1:
                row["scoped_outputs_byte_equal"] = True
        else:
            row["accepted_outputs_byte_equal"] = True
        receipts[name] = row
    return receipts


def one(bins, arm, job):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    p = run(bins, arm, job, stdout=subprocess.DEVNULL)
    elapsed = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if p.returncode:
        raise RuntimeError(p.stderr.decode(errors="replace"))
    user = round((after.ru_utime - before.ru_utime) * 1e9)
    system = round((after.ru_stime - before.ru_stime) * 1e9)
    return {"wall_ns": elapsed, "child_user_ns": user, "child_system_ns": system, "child_cpu_ns": user + system}


def measure(bins, cases, blocks):
    rng = random.Random(SEED)
    schedules = {}
    for name, job in cases.items():
        arms = [arm for arm in bins if not (name.startswith("joined/") and arm == "baseline")]
        for arm in arms:
            run(bins, arm, job, stdout=subprocess.DEVNULL, check=True)
        orders = list(permutations(arms))
        schedules[name] = orders * (blocks // len(orders))
        rng.shuffle(schedules[name])
    rows = []
    for block in range(blocks):
        names = list(cases)
        rng.shuffle(names)
        for name in names:
            for pos, arm in enumerate(schedules[name][block], 1):
                timing = one(bins, arm, cases[name])
                rows.append({"block": block + 1, "workload": name, "position": pos, "arm": arm, **timing})
    return rows


def quartiles(values):
    q25, median, q75 = statistics.quantiles(values, n=4, method="inclusive")
    return {"median": median, "q25": q25, "q75": q75}


def summarize(rows, cases, blocks):
    result = {}
    for name in cases:
        data = [r for r in rows if r["workload"] == name]
        arms = sorted({r["arm"] for r in data})
        summary = {}
        for metric in ("wall_ns", "child_cpu_ns"):
            by_block = [{r["arm"]: r[metric] for r in data if r["block"] == b} for b in range(1, blocks + 1)]
            item = {"ms": {arm: quartiles([block[arm] / 1e6 for block in by_block]) for arm in arms}}
            if "baseline" in arms:
                item["paired_candidate_baseline"] = quartiles([b["candidate"] / b["baseline"] for b in by_block])
                item["paired_delta_ms"] = quartiles([(b["candidate"] - b["baseline"]) / 1e6 for b in by_block])
            if "repair" in arms:
                for ref in ["candidate", "baseline"] if "baseline" in arms else ["candidate"]:
                    ratios = [b["repair"] / b[ref] for b in by_block]
                    item["repair_" + ref] = {
                        "ratio": quartiles(ratios),
                        "delta_ms": quartiles([(b["repair"] - b[ref]) / 1e6 for b in by_block]),
                        "slower_blocks": sum(r > 1 for r in ratios)}
            summary[metric] = item
        result[name] = summary
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--baseline", type=Path, default=ROOT / ".research-cache/ffmpeg/releases" / PARENT / "core/.lake/build/bin")
    p.add_argument("--stage", type=Path, default=ROOT / ".research-cache/private-procs-96ea",
                   help="isolated candidate checkout containing its binaries and the joined fixture")
    p.add_argument("--repair-bin", type=Path, help="also check the separately built indexed candidate")
    p.add_argument("--repair-revision", help="exact Git revision or an explicit prepublication description")
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--measure", type=Path, metavar="RESULT_JSON")
    args = p.parse_args()
    stage = args.stage.resolve()
    bins = {"baseline": args.baseline.resolve(), "candidate": stage / "core/.lake/build/bin"}
    if args.repair_bin:
        if not args.repair_revision:
            p.error("--repair-bin requires --repair-revision")
        bins["repair"] = args.repair_bin.resolve()
    blocks = 24 if "repair" in bins else 20
    cases = jobs(stage, args.scratch.resolve())
    receipts = qualify(bins, cases)
    if not args.measure:
        print(json.dumps(receipts, indent=2))
        return
    def label(v):
        return str(v).replace(str(ROOT), "$VIVE_ROOT").replace(str(args.scratch.resolve()), "$SYNTHETIC")
    tools = {arm: {tool: {"path": label(directory / tool), "bytes": (directory / tool).stat().st_size} for tool in TOOLS}
             for arm, directory in bins.items()}
    out = {"baseline_revision": PARENT, "first_scoped_revision": FIRST, "repair_revision": args.repair_revision,
           "candidate_sources": ["core/Vive/Values/Syntax.lean", "core/Vive/Values/Check.lean"],
           "binaries": tools, "lean_toolchain": (stage / "core/lean-toolchain").read_text().strip(),
           "host": {"cpu": subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip(),
                    "platform": platform.platform(), "python": platform.python_version()},
           "commands": {n: [t, *[label(a) for a in args]] for n, (t, args) in cases.items()},
           "qualification": {n: {k:label(v) if k == "baseline_error" else v for k,v in rec.items()} for n,rec in receipts.items()},
           "design": {"blocks": blocks, "seed": SEED, "order": "all eligible arm orders equally often per accepted case; shuffle cases per block",
                      "warmup": "one full untimed invocation per eligible binary/workload following qualification",
                      "wall_clock": "perf_counter_ns before process creation through exit; stdout /dev/null",
                      "cpu_clock": "completed child's user+system CPU from getrusage; process sequential"}}
    out["loadavg_start"] = os.getloadavg()
    out["started_utc"] = datetime.now(timezone.utc).isoformat()
    rows = measure(bins, cases, blocks)
    out["ended_utc"] = datetime.now(timezone.utc).isoformat()
    out["loadavg_end"] = os.getloadavg()
    out["summary"] = summarize(rows, cases, blocks)
    raw = args.measure.with_suffix(".tsv")
    out["raw_rows"] = raw.name
    out["observations"] = len(rows)
    args.measure.parent.mkdir(parents=True, exist_ok=True)
    with raw.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    args.measure.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
