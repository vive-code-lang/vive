"""Replay structural owning-set lifecycles with ordinary and held malloc calls."""
import argparse
from collections import defaultdict
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import FLAGS, POLICIES, REVISIONS, ROOT, controls, original_meter, provider, run
sys.path.insert(0, str(HERE.parent))
from child_clock import busy, child_cpu

ROLES = ("stock", "candidate", "cpp", "rust")
SIZES = (0, 1, 2, 4, 5, 9, 33, 4096, 65536)
FIELDS = ("malloc", "calloc", "initial_realloc", "free", "resizes", "actual16")


def regrade(history, meter, gold):
    grade = {}
    for mode, data in history["modes"].items():
        orders = defaultdict(list)
        for r in data["timings"]:
            if r["digest"] != gold[r["records"]] or r["elapsed_ns"] <= 0 or r["repeats"] != 8:
                raise ValueError(("original clock frame", mode, r))
            orders[r["records"], r["reserved"], r["block"]].append((r["order"], r["app"]))
        for n in (4096, 65536):
            for reserved in (0, 1):
                actual = {tuple(a for _, a in sorted(orders[n, reserved, b])) for b in range(24)}
                if actual != set(itertools.permutations(ROLES)):
                    raise ValueError(("historical four-role order", mode, n, reserved))
        for r in data["allocations"]:
            if (r["digest"] != gold[r["n"]] or r["expected16"] != meter.expected_payloads("set", r["n"])
                    or r["malloc"] + r["calloc"] + r["initial_realloc"] != r["free"]):
                raise ValueError(("original allocation frame", mode, r))
        paired = summarize(data["timings"], {r: r for r in ROLES})
        lines = []
        for n, reserved in itertools.product((4096, 65536), (0, 1)):
            rows = [r for r in data["timings"] if (r["records"], r["reserved"]) == (n, reserved)]
            medians = [statistics.median(r["elapsed_ns"]/r["repeats"] for r in rows if r["app"] == role)/1e6
                       for role in ROLES]
            pairs = [r for r in paired if (r["records"], r["reserved"]) == (n, reserved)]
            ratios = [f'{r["median"]:.3f}[{r["q1"]:.3f},{r["q3"]:.3f}]({r["wins"]}/{r["pairs"]})' for r in pairs]
            lines.append(" ".join([str(n), str(reserved), str(pairs[0]["pairs"]),
                                   ",".join(f"{v:.3f}" for v in medians), *ratios]))
        if lines != data["summary_lines"]:
            raise ValueError(("historical paired summary", mode, lines, data["summary_lines"]))
        grade[mode] = dict(clock_children=len(data["timings"]), allocator_rows=len(data["allocations"]),
                           paired_groups=len(orders), summary_lines=lines,
                           payload_count_differences=sum(r["actual16"] != r["expected16"] for r in data["allocations"]))
    return grade


def sites(directory, core, cc, role, reserved, want):
    dest = directory / "sites"
    exe = dest / "set"
    if not exe.is_file():
        dest.mkdir(exist_ok=True)
        run([cc, "-O3", "-c", HERE / "sites.c", "-o", dest / "audit.o"])
        run([cc, *FLAGS, "-std=c11", "-DVIVE_OBSERVE=0", "-gline-tables-only", "-I", core / "runtime",
             "-c", directory / "set.c", "-o", dest / "debug.o"])
        for name, obj in (("ordinary", directory / "ordinary/set.o"), ("debug", dest / "debug.o")):
            run(["objcopy", "-O", "binary", "-j", ".text", obj, dest / (name + ".text")])
        if (dest / "ordinary.text").read_bytes() != (dest / "debug.text").read_bytes():
            raise ValueError(("debug line tables changed the sampled code", role))
        run([cc, "-no-pie", directory / "audit-driver.o", dest / "audit.o", dest / "debug.o",
             "-pthread", "-lm", "-ldl", "-o", exe])
    child = subprocess.run([exe, "33", str(reserved), "1"], text=True, capture_output=True, check=True)
    if int(child.stdout.split()[0]) != want:
        raise ValueError(("site observer output", role, reserved, child.stdout))
    records = []
    for line in child.stderr.splitlines():
        pc, count = line.split()
        names = run(["addr2line", "-e", exe, "-i", "-f", hex(int(pc, 16) - 1)]).splitlines()
        stack = []
        for name, loc in zip(names[::2], names[1::2], strict=True):
            if name != "??":
                filename, position = loc.rsplit(":", 1)
                filename = Path(filename).name
                stack.append([name, ("issued.c" if filename == "set.c" else filename) + ":" + position])
        records.append(dict(pc=pc, count=int(count), stack=stack))
    return records


def order(history, mode, args):
    if args.seed is None:
        rows = [(r["block"], r["records"], r["reserved"], r["app"]) for r in history["modes"][mode]["timings"]]
    else:
        rng = random.Random(args.seed)
        cases = list(itertools.product((4096, 65536), (0, 1)))
        orders = {case: list(itertools.permutations(ROLES)) for case in cases}
        for case in cases:
            rng.shuffle(orders[case])
        rows = []
        for block in range(24):
            rng.shuffle(cases)
            for case in cases:
                rows.extend((block, *case, r) for r in orders[case][block])
    return [(b, n, reserved, role) for b, n, reserved, role in rows
            if b < args.blocks and n in args.sizes and reserved in args.reserved and role in args.roles]


def summarize(rows, labels):
    cells = defaultdict(dict)
    for r in rows:
        cells[r["records"], r["reserved"], r["block"]][r["app"]] = r["elapsed_ns"]
    result = []
    pairs = [(labels["candidate"], labels["stock"]), (labels["stock"], "cpp"),
             (labels["candidate"], "cpp"), (labels["stock"], "rust"), (labels["candidate"], "rust")]
    for n, reserved in sorted({(n, r) for n, r, _ in cells}):
        for a, b in pairs:
            values = [v[a] / v[b] for (nn, rr, _), v in cells.items() if (nn, rr) == (n, reserved) and a in v and b in v]
            if values:
                quartiles = statistics.quantiles(values, n=4, method="inclusive") if len(values) > 1 else [values[0]] * 3
                result.append(dict(records=n, reserved=reserved, numerator=a, denominator=b, pairs=len(values),
                                   median=statistics.median(values), q1=quartiles[0], q3=quartiles[2],
                                   wins=sum(x < 1 for x in values)))
    return result


def measure(args, history, meter, gold):
    labels = dict(zip(ROLES, ("before", "after", "cpp", "rust") if args.shipping else ROLES))
    start = time.monotonic()
    native = {r: provider(args, labels[r]) for r in args.roles if r in ("stock", "candidate")}
    control = args.cache / "controls"
    if any(r not in native for r in args.roles):
        _, control = controls(args)
    prepared = time.monotonic()
    def program(mode, role, audit=False):
        suffix = "-audit" if audit else ""
        return (native[role][0] / mode / ("set" + suffix) if role in native
                else control / ("set-" + role + suffix))
    observations = {}
    for mode in args.policies:
        ordinary, allocation, references, warm, records, attempts = [], [], [], [], [], []
        old_alloc = {(r["n"], r["reserved"], r["app"]): r for r in history["modes"][mode]["allocations"]}
        sizes = SIZES if args.full else (0, 33, *args.sizes)
        for n in dict.fromkeys(sizes):
            for reserved in args.reserved:
                for role in args.roles:
                    exe = program(mode, role)
                    meter.invoke(exe, n, reserved, 1, gold[n])
                    ordinary.append(dict(n=n, reserved=reserved, app=labels[role], digest=gold[n]))
                    if n in (33, 4096, 65536):
                        _, raw = meter.invoke(program(mode, role, True), n, reserved, 1, gold[n])
                        values = dict(zip(FIELDS, map(int, raw.split()), strict=True))
                        if values["malloc"] + values["calloc"] + values["initial_realloc"] != values["free"]:
                            raise ValueError(("unbalanced physical allocations", mode, n, reserved, role, values))
                        old = old_alloc[n, reserved, role]
                        allocation.append(dict(n=n, reserved=reserved, app=labels[role],
                                               expected16=meter.expected_payloads("set", n), **values, digest=gold[n],
                                               original_fields_match=all(values[k] == old[k] for k in FIELDS)
                                               if not args.shipping or role not in native else None))
                    if n <= 33 and role in native:
                        _, core, source, _ = native[role]
                        value = json.loads(run([core / ".lake/build/bin/nativeC", "reference", source,
                                                "set_run", str(n), str(reserved)]))
                        if value != {"status": "ok", "result": gold[n]}:
                            raise ValueError(("checked reference", role, n, reserved, value))
                        references.append(dict(app=labels[role], n=n, reserved=reserved, result=value))
        schedule = order(history, mode, args)
        for n, reserved, role in dict.fromkeys((n, r, role) for _, n, r, role in schedule):
            meter.invoke(program(mode, role), n, reserved, 8, gold[n])
            warm.append(dict(records=n, reserved=reserved, app=labels[role], repeats=8, digest=gold[n]))
        for (block, n, reserved), group in itertools.groupby(schedule, key=lambda x: x[:3]):
            group = list(group)
            for attempt in range(8):
                before = busy(args.sibling)
                group_rows = []
                for position, (_, _, _, role) in enumerate(group):
                    cpu_start, wall_start = child_cpu(), time.monotonic_ns()
                    duration, _ = meter.invoke(program(mode, role), n, reserved, 8, gold[n])
                    group_rows.append(dict(block=block, records=n, reserved=reserved, order=position, app=labels[role],
                                           repeats=8, elapsed_ns=duration, digest=gold[n], child_cpu_ns=round((child_cpu()-cpu_start)*1e9),
                                           wall_ns=time.monotonic_ns()-wall_start))
                after = busy(args.sibling)
                ticks = after-before if before is not None else None
                attempts.append(dict(block=block, records=n, reserved=reserved, attempt=attempt,
                                     sibling_ticks=ticks, rows=group_rows if ticks else []))
                if not ticks:
                    records.extend(group_rows)
                    break
            else:
                raise RuntimeError(("parked sibling remained active", args.sibling, mode, block, n, reserved))
        observations[mode] = dict(ordinary=ordinary, allocations=allocation, references=references, warmups=warm,
                                  timed=records, attempts=attempts, paired=summarize(records, labels))
    locations = {}
    artifacts = {}
    if args.full or args.sites:
        for role in args.roles:
            exe = program("ordinary", role)
            text = next(line.split() for line in run(["size", "-A", "-d", exe]).splitlines()
                        if line.split()[:1] == [".text"])
            observation = dict(text_bytes=int(text[1]), text_address=int(text[2]),
                               original_text=history["artifacts"]["text"][role] if not args.shipping or role not in native else None)
            if role in native:
                obj = native[role][0] / "ordinary/set.o"
                rows = [line.split() for line in run(["nm", "-S", "--size-sort", obj]).splitlines() if line.strip()]
                observation["object_symbols"] = [[int(address, 16), int(size, 16), kind, symbol]
                                                 for address, size, kind, symbol in rows]
                if not args.shipping:
                    observation["original_symbols_match"] = observation["object_symbols"] == history["artifacts"]["object_symbols"][role]
            artifacts[labels[role]] = observation
        for role, (directory, core, _, _) in native.items():
            for reserved in args.reserved:
                rows = sites(directory, core, args.cc, labels[role], reserved, gold[33])
                expected = history["sites"][f"{role}/{reserved}"]
                locations[f"{labels[role]}/{reserved}"] = dict(sites=rows,
                    original_stacks_and_counts=sorted((r["count"], r["stack"]) for r in rows)
                    == sorted((r["count"], r["stack"]) for r in expected) if not args.shipping else None)
    return dict(cohort="shipping" if args.shipping else "historical", roles={labels[r]: native[r][3] for r in native},
                setup_seconds=prepared-start, observation_seconds=time.monotonic()-prepared, cpu=args.cpu,
                sibling=args.sibling, policies=observations, allocation_sites=locations, artifacts=artifacts)


def main():
    start = time.monotonic()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_HISTORY_DIR", ROOT)))
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/structural-set-renderer")
    p.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    p.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    for role in REVISIONS:
        p.add_argument("--" + role + "-core", type=Path)
    p.add_argument("--full", action="store_true")
    p.add_argument("--shipping", action="store_true")
    p.add_argument("--sites", action="store_true")
    p.add_argument("--allocation-intervention", action="store_true",
                   help="exchange the owner.from allocation result and deny real 16-byte requests")
    p.add_argument("--regrade", action="store_true")
    p.add_argument("--sizes", type=int, nargs="+", choices=(4096, 65536))
    p.add_argument("--reserved", type=int, nargs="+", choices=(0, 1), default=[0, 1])
    p.add_argument("--roles", nargs="+", choices=ROLES, default=list(ROLES))
    p.add_argument("--policies", nargs="+", choices=POLICIES, default=list(POLICIES))
    p.add_argument("--blocks", type=int, choices=range(1, 25))
    p.add_argument("--seed", type=int, help="reshuffle the original four-role permutations")
    p.add_argument("--cpu", type=int)
    p.add_argument("--sibling", type=int)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    args.blocks = args.blocks or (24 if args.full else 1)
    args.sizes = args.sizes or ([4096, 65536] if args.full else [4096])
    with gzip.open(HERE / "history.json.gz", "rt") as f:
        history = json.load(f)
    meter = original_meter(args)
    gold = {n: meter.digest("set", n) for n in SIZES}
    report = dict(original=regrade(history, meter, gold))
    if not args.regrade:
        args.cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
        os.sched_setaffinity(0, {args.cpu})
        if args.allocation_intervention:
            from owner_alloc import compare
            report["allocation_intervention"] = compare(args, gold)
        else:
            report["observations"] = measure(args, history, meter, gold)
    report["wall_seconds"] = time.monotonic()-start
    data = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
