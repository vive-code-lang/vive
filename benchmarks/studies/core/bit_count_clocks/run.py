"""Time the original bounded unary or Matroska conversion exports at their three link residues."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from observations import ARMS, HOSTS, MODES, PADS, expected, original, reconcile, summarize
from prepare import build, options, symbol
from benchmarks.studies.ffmpeg import sibling_ticks

FAMILIES = {"prototype": "matroska", "ebml": "matroska-final", "unary": "wordwise"}
DEFAULT_CALLS = 65536


def cells(args):
    shapes = MODES[args.suite]
    result = []
    for host in HOSTS:
        for shape in shapes:
            for pad in PADS:
                name = f"{host}-{shape}-{pad}"
                if args.cell:
                    selected = any(x in name for x in args.cell)
                else:
                    selected = args.all or (shape == ("long" if args.suite == "unary" else "wide") and pad == 16)
                if selected:
                    result.append((host, shape, pad))
    if not result:
        raise ValueError("no original clock cell matches this selection")
    return set(result)


def schedule(suite, chosen, full):
    rows = [r for r in original("timings", suite) if (r["cc"], r["shape"], int(r["address_mod64"])) in chosen]
    if full:
        return rows
    # Each original first cycle contains all 24 permutations. Keep the four
    # cyclic rotations of its first order in their actual chronological order.
    groups = defaultdict(lambda: defaultdict(list))
    for row in rows:
        if int(row["trial"]) < 24:
            groups[row["cc"], row["shape"], row["address_mod64"]][row["trial"]].append(row["arm"])
    admitted = set()
    for key, trials in groups.items():
        first = next(iter(trials.values()))
        rotations = [first[i:] + first[:i] for i in range(len(first))]
        admitted.update((*key, trial) for trial, order in trials.items() if order in rotations)
    return [r for r in rows if (r["cc"], r["shape"], r["address_mod64"], r["trial"]) in admitted]


def child(exe, mode, calls, suite, sibling):
    before = sibling_ticks.sample(sibling)
    start = time.time_ns()
    argv = [exe, str(mode), str(calls)]
    process = subprocess.Popen(argv, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    output, errors = process.communicate()
    end = time.time_ns()
    after = sibling_ticks.sample(sibling)
    if process.returncode:
        raise subprocess.CalledProcessError(process.returncode, argv, output, errors)
    elapsed, digest = map(int, output.split())
    if digest != expected(suite, mode, calls) or elapsed <= 0 or errors:
        raise ValueError((exe, mode, calls, output, errors))
    return dict(pid=process.pid, elapsed_ns=elapsed, digest=digest, start_utc_ns=start, end_utc_ns=end,
                **sibling_ticks.delta(sibling, before, after))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=FAMILIES)
    options(parser)
    parser.add_argument("--all", action="store_true", help="all 24 original cells and two cycles of all 24 arm orders")
    parser.add_argument("--quick", action="store_true", help="four balanced original orders per selected cell")
    parser.add_argument("--cell", action="append", help="substring of a clang-18/gcc-13, shape and link-residue name")
    parser.add_argument("--calls", type=int, help="calls per measured child")
    parser.add_argument("--cpu", type=int, help="pin measured children to this allowed Linux CPU")
    parser.add_argument("--original-products", type=Path, help="use the unpacked original records-and-products archive")
    parser.add_argument("--archived-only", action="store_true", help="regrade all original medians, ratios and checksums")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--check-only", action="store_true", help="execute complete 256-input checks without a measured sample")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.list:
        for h, s, p in sorted(cells(argparse.Namespace(suite=args.suite, cell=args.cell, all=True))):
            print(h, s, p)
        return
    if args.archived_only:
        rows = reconcile(args.suite)
        print(f"{len(rows)} original cells, {len(rows) * 4} arm medians, 4,608 timed and 96 warm checksums")
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(json.dumps(rows, indent=2) + "\n")
        return
    chosen = cells(args)
    full = args.all and not args.quick
    calls = args.calls if args.calls is not None else (1048576 if full else DEFAULT_CALLS)
    if calls < 1:
        raise ValueError("the measured call count must be positive")
    if args.original_products and args.compiler != "historical":
        raise ValueError("the original product archive supplies historical actors")
    products = {h: (args.original_products / FAMILIES[args.suite] / h if args.original_products
                    else build(args, args.suite, h)) for h in HOSTS if any(c[0] == h for c in chosen)}
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sibling = sibling_ticks.sibling_of(cpu)
    name = symbol(args.suite)
    warm = []
    for r in original("warm", args.suite):
        h, mode, pad = r["cc"], int(r["mode"]), int(r["pad"])
        if (h, MODES[args.suite][mode], pad) not in chosen:
            continue
        arm = r["arm"]
        exe = products[h] / f"{arm}-{name}-{pad}"
        warm.append(dict(cc=h, shape=MODES[args.suite][mode], pad=pad, arm=arm, calls=256,
                         **child(exe, mode, 256, args.suite, sibling)))
    rows = []
    if not args.check_only:
        for r in schedule(args.suite, chosen, full):
            h, shape, pad, arm = r["cc"], r["shape"], int(r["address_mod64"]), r["arm"]
            exe = products[h] / f"{arm}-{name}-{pad}"
            sample = child(exe, MODES[args.suite].index(shape), calls, args.suite, sibling)
            rows.append(dict(cc=h, shape=shape, address_mod64=pad, arm=arm, trial=int(r["trial"]),
                             position=int(r["position"]), cpu=cpu, calls=calls, **sample))
    medians = summarize(rows) if rows else []
    report = dict(suite=args.suite, compiler=args.compiler, source="retained ELF" if args.original_products else "rebuilt",
                  cpu=cpu, warm=warm, samples=rows, cells=medians)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(warm)} complete bank checks, {len(rows)} timed children, {len(medians)} four-arm cells")


if __name__ == "__main__":
    main()
