"""Compare nativeC end-to-end compile latency before and after late graph pruning (Linux)."""
import argparse
import csv
import json
import os
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
import tempfile

from run import CORE, ORDINARY, generate, measure


def graph(kind, n, folder):
    lines = ["pub proc main in x ok x:word err x:word", "  set x 0"]
    tails = []
    if kind == "call-fanout":
        for i in range(n - 1):
            lines.extend([f"  branch arm{i} more{i}", f"more{i}:"])
        lines.append(f"  jump arm{n-1}")
        for i in range(n):
            lines.extend([f"arm{i}:", f"  tail leaf{i}"])
            tails.extend([f"proc leaf{i} in x:word ok = err =", f"  add x x {i+1}", "  return ok", "end"])
    else:
        lines.extend(["  save x 73", "  restore x x -> live dead", "dead:", "  tail dead0", "live:"])
        live = n // 2 if kind == "mixed-chain" else 0
        lines.append("  tail live0" if live else "  return ok")
        for prefix, size in [("dead", n-live), ("live", live)]:
            for i in range(size):
                end = "  return ok" if i+1 == size else f"  tail {prefix}{i+1}"
                tails.extend([f"proc {prefix}{i} in x:word ok = err =", "  add x x 1", end, "end"])
    src = folder / f"{kind}-{n}.vive"
    src.write_text("\n".join([*lines, "end", *tails]) + "\n")
    return [src]


def cascade(n, folder):
    slots = " ".join(f"bank{i}" for i in range(n))
    lines = [f"pub proc main in result {slots} ok result:word err -", "  set result 0"]
    for i in range(n-1):
        lines.extend([f"  restore result bank{i} -> push{i} next{i}", f"push{i}:",
                      f"  save bank{i+1} 83", f"  jump next{i}", f"next{i}:"])
    lines.extend([f"  restore result bank{n-1} -> hit done", "hit:", "  set result 99",
                  "done:", "  return ok", "end"])
    src = folder / f"cascade-{n}.vive"
    src.write_text("\n".join(lines) + "\n")
    return [src]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--before", required=True, type=Path)
    ap.add_argument("--after", required=True, type=Path)
    ap.add_argument("--before-label", required=True)
    ap.add_argument("--after-label", required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cpu", type=int, required=True)
    ap.add_argument("--ordinary-pairs", type=int, default=16)
    ap.add_argument("--broad-pairs", type=int, default=8)
    args = ap.parse_args()
    if any(n < 4 or n % 2 for n in [args.ordinary_pairs, args.broad_pairs]):
        ap.error("pair counts must be even and at least four")
    args.out.mkdir(parents=True, exist_ok=True)
    compilers = {"before": args.before.resolve(), "after": args.after.resolve()}
    os.sched_setaffinity(0, {args.cpu})
    rng = random.Random(463)
    samples, output = [], {}
    with tempfile.TemporaryDirectory(prefix="vive-late-reach-") as tmp:
        folder = Path(tmp)
        cases = {name: (cli, args.ordinary_pairs) for name, cli in ORDINARY.items()}
        cases["map"] = ([CORE/"bench/collections/map.vive"], args.ordinary_pairs)
        cases["fork"] = ([CORE/"bench/optimizer/reach/fork.vive"], args.ordinary_pairs)
        for kind in ["join", "distinct-join"]:
            cases[f"{kind}-1024"] = (generate(kind, 1024, folder), args.broad_pairs)
        for kind, sizes in [("call-fanout", [1024]), ("dead-chain", [128, 512, 1024]), ("mixed-chain", [1024])]:
            for n in sizes:
                cases[f"{kind}-{n}"] = (graph(kind, n, folder), args.broad_pairs)
        for n in [32, 128, 256]:
            cases[f"cascade-{n}"] = (cascade(n, folder), args.broad_pairs)
        for case, (cli, _) in cases.items():
            contents = {name: subprocess.check_output([exe, *cli], timeout=30)
                        for name, exe in compilers.items()}
            output[case] = {
                "emitted_bytes": {k: len(c) for k,c in contents.items()},
                "defined_procedures": {k: len(re.findall(rb"^static [^;\n]*vv_(?:rt_)?p_\d+\([^;\n]*\) \{$",
                                                          c, re.M)) for k,c in contents.items()},
                "identical_c": contents["before"] == contents["after"],
            }
        for trial in range(max(n for _,n in cases.values())):
            for case in rng.sample(list(cases), len(cases)):
                cli, pairs = cases[case]
                if trial >= pairs:
                    continue
                order = ["before", "after"] if trial % 2 == 0 else ["after", "before"]
                for slot, name in enumerate(order):
                    status, wall, cpu, peak = measure([compilers[name], *cli])
                    if status:
                        raise RuntimeError(f"{case} {name}: compiler exited {status}")
                    samples.append(dict(case=case, trial=trial, order=slot, compiler=name,
                                        wall_ms=wall, cpu_ms=cpu, peak_mib=peak))
    table = "late-reach.tsv"
    with (args.out / table).open("w") as f:
        writer = csv.DictWriter(f, fieldnames=samples[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(samples)
    metrics = ["wall_ms", "cpu_ms", "peak_mib"]
    for case, stats in output.items():
        vals = {name: [r for r in samples if r["case"] == case and r["compiler"] == name]
                for name in compilers}
        stats["median"] = {name: {m: statistics.median(r[m] for r in arr) for m in metrics}
                           for name, arr in vals.items()}
        ratios = [b["wall_ms"]/a["wall_ms"] for a,b in zip(vals["before"], vals["after"])]
        stats["paired_wall_ratio_q1_median_q3"] = statistics.quantiles(ratios, method="inclusive")
    cpu_model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name"))
    report = dict(scope="Fresh nativeC processes parse, infer, optimize and write C to /dev/null after one warm "
                        "run per binary/case. Child wait4 reports CPU and peak RSS. The launcher's inherited "
                        "resident set can set a floor on reported peak RSS for small cases.",
                  before=args.before_label, after=args.after_label, cpu=args.cpu, model=cpu_model,
                  platform=platform.platform(), ordinary_pairs=args.ordinary_pairs, broad_pairs=args.broad_pairs,
                  samples=table, cases=output)
    (args.out/"late-reach.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
