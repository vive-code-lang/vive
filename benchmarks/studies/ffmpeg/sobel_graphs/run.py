#!/usr/bin/env python3
"""Clock the original registered HD Sobel graph and its independent row treatments."""
import argparse
from collections import deque
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT)]
import products
from benchmarks.studies.ffmpeg.reservation_products.sdk import configured
from benchmarks.toolchain_sources import issuer_lock

SEED = 87103913
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
FLAGS = ["--disable-autodetect", "--disable-doc", "--disable-debug", "--enable-version3",
         "--enable-zlib", "--enable-sdl2", "--enable-ffplay", "--enable-filter=ashowinfo"]
MEDIAN = statistics.median


def stock(args):
    if args.stock_sdk:
        return args.stock_sdk.resolve()
    archive = args.ffmpeg_archive or args.cache / "sobel-graphs/ffmpeg-8.1.1.tar.gz"
    with issuer_lock(archive):
        if not archive.exists():
            with TemporaryDirectory(dir=archive.parent) as temp:
                download = Path(temp) / "archive"
                urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + FFMPEG, download)
                download.rename(archive)
    _, build = configured(args.cache / "sobel-graphs/stock-sdk", archive, args.cc, FLAGS, args.jobs)
    return build


def rotate(order):
    return [order[i:] + order[:i] for i in range(len(order))]


def plan(family, roles, original, full, seed):
    if not full:
        return [rotate(roles)]
    if family == "shipping":
        order = list(roles)
        random.Random(seed).shuffle(order)
        return [rotate(order), rotate(list(reversed(order)))]
    if family in ("sqrt", "multiview"):
        return [[tuple("stock" if r == "native" else "callback" if family == "sqrt" and r == "held" else r
                       for r in block["rows"][0]["order"])] for block in original]
    orders = [("reference", *p) for p in itertools.permutations(("held", "null", "new")) for _ in range(2)]
    random.Random(seed).shuffle(orders)
    return [rotate(order) for order in orders]


def topology(cpu):
    value = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    members = set()
    for item in value.split(","):
        bounds = [int(x) for x in item.split("-")]
        members.update(range(bounds[0], bounds[-1] + 1))
    return next((x for x in sorted(members) if x != cpu), None)


def ticks(cpu):
    if cpu is None:
        return (0, 0)
    with open("/proc/stat") as source:
        line = next(row for row in source if row.startswith(f"cpu{cpu} "))
    values = [int(x) for x in line.split()[1:9]]
    return sum(values) - values[3] - values[4], values[3] + values[4]


def argv(binary, mode, frames, output):
    return list(map(str, [binary, mode, "1920", "1080", "gray", ".875", "-.5", "1", "0",
                          frames, "auto", "0", "1", output, "-"]))


def verify(residents, work):
    oracle = gzip.decompress((products.FRAME / "stock-gray.raw.gz").read_bytes())
    result = []
    for role, program in residents.items():
        output = work / (role + ".gray")
        command = argv(program, "frame", 1, output)
        response = json.loads(subprocess.check_output(command))
        if output.read_bytes() != oracle:
            raise ValueError(f"{role} differs from the retained complete stock HD frame at {output}")
        result.append(dict(role=role, argv=command, output_bytes=len(oracle), application=response))
    return result


def observe(binary, frames, sibling):
    cmd = argv(binary, "bench", frames, "-")
    cpu, = os.sched_getaffinity(0)
    primary_start, sibling_start = ticks(cpu), ticks(sibling)
    started, wall_start = time.time_ns(), time.monotonic_ns()
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as child:
        pid, status, usage = os.wait4(child.pid, 0)
        outer_wall = time.monotonic_ns() - wall_start
        ended = time.time_ns()
        child.returncode = os.waitstatus_to_exitcode(status)
        output = child.stdout.read()
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, cmd)
    primary = [b - a for a, b in zip(primary_start, ticks(cpu))]
    secondary = [b - a for a, b in zip(sibling_start, ticks(sibling))]
    observation = json.loads(output)
    if observation["frames"] != frames or observation["first"] != 0:
        raise ValueError(f"unexpected Sobel resident output from {binary}")
    return dict(pid=pid, argv=cmd, cpu_ns=observation["cpu_ns"], wall_ns=observation["wall_ns"],
                frames=frames, first=observation["first"], primary_busy_idle=primary, sibling_busy_idle=secondary,
                started=started, ended=ended, outer_wall_ns=outer_wall,
                outer_cpu_ns=round((usage.ru_utime + usage.ru_stime) * 1e9),
                involuntary=usage.ru_nivcsw, major_faults=usage.ru_majflt)


def measured(family, orders, residents, frames, sibling, full):
    queue = deque(enumerate(orders))
    result = []
    missed = 0
    while queue:
        number, rotations = queue.popleft()
        rows = [dict(order=order, samples={role: observe(residents[role], frames, sibling) for role in order})
                for order in rotations]
        samples = [s for row in rows for s in row["samples"].values()]
        good = all(s["cpu_ns"] / s["wall_ns"] >= .99 and s["sibling_busy_idle"][0] == 0 for s in samples)
        if sibling is not None:
            if family == "fma" and full:
                good = good and all(s["sibling_busy_idle"][1] > 0 for s in samples)
            else:
                good = good and sum(s["sibling_busy_idle"][1] for s in samples) > 0
        result.append(dict(block=number, accepted=good, rows=rows))
        if not good and (not full or family in ("fma", "shipping")):
            queue.append((number, rotations))
            missed += 1
            if missed >= 12:
                break
        else:
            missed = 0
    return result


def summary(blocks):
    accepted = [block for block in blocks if block["accepted"]]
    rows = [r for b in accepted for r in b["rows"]]
    counts = dict(attempts=len(blocks), accepted_blocks=len(accepted), accepted_groups=len(rows),
                  children=sum(len(r["samples"]) for b in blocks for r in b["rows"]),
                  accepted_children=sum(len(r["samples"]) for r in rows))
    if not rows:
        return counts
    actors = rows[0]["samples"].keys()
    clocks = {}
    for metric in ("cpu_ns", "wall_ns"):
        medians = {r: MEDIAN(row["samples"][r][metric] for row in rows) for r in actors}
        paired = {}
        for a, b in itertools.permutations(actors, 2):
            per_block = [MEDIAN(row["samples"][a][metric] for row in block["rows"]) /
                         MEDIAN(row["samples"][b][metric] for row in block["rows"]) for block in accepted]
            paired[a + "/" + b] = MEDIAN(per_block)
        clocks[metric] = dict(arm_median=medians, median_of_block_ratios=paired)
    return dict(**counts, clocks=clocks)


def run(args):
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))[args.family]
    if args.history:
        return dict(source="original", family=args.family, summary=summary(original))
    family = "shipping" if args.shipping else args.family
    roles = products.SHIPPING if args.shipping else products.HISTORICAL[family]
    cores = products.stage(args, roles)
    if args.stage_only:
        return dict(sources={role: dict(source=str(s), issuer=str(c)) for role, (s, c) in cores.items()})
    args.stock_sdk = stock(args)
    programs = products.build(args, roles, cores)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    sibling = topology(cpu)
    os.sched_setaffinity(0, {cpu})
    os.setpriority(os.PRIO_PROCESS, 0, 19)
    frames = 16 if args.full else 2
    selected = {r: programs[r] for r in roles}
    checks = verify(selected, args.artifacts)
    report = dict(source="source-built", family=family, frames=frames, warmup_frames=3,
                  cpu=cpu, sibling=sibling, wire_checks=checks)
    if not args.check_only:
        orders = plan(family, roles, original, args.full, args.seed)
        blocks = measured(family, orders, selected, frames, sibling, args.full)
        report.update(planned_blocks=len(orders), blocks=blocks, summary=summary(blocks))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=products.HISTORICAL)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--stock-sdk", type=Path)
    parser.add_argument("--ffmpeg-archive", type=Path)
    parser.add_argument("--issuer", action="append", default=[], metavar="SOURCE=CORE")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--shipping", action="store_true", help="compare stock, C++, Rust and b5/c601 on the registered FMA graph")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.shipping and (args.family != "fma" or args.history):
        parser.error("--shipping selects the source-built FMA comparison")
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    args.lake = shutil.which(args.lake) or args.lake
    args.issuers = {key: Path(value).resolve() for key, value in (item.split("=", 1) for item in args.issuer)}
    with TemporaryDirectory() as tmp:
        args.artifacts = (args.artifacts or Path(tmp)).resolve()
        args.artifacts.mkdir(parents=True, exist_ok=True)
        report = run(args)
        result = json.dumps(report, indent=2) + "\n"
        if args.out:
            args.out.write_text(result)
        else:
            print(result, end="")
        if "summary" in report and report["summary"]["accepted_blocks"] == 0:
            raise SystemExit("no Sobel graph timing block passed the physical admission policy")
        if "planned_blocks" in report and (args.shipping or args.family == "fma" or not args.full):
            if report["summary"]["accepted_blocks"] != report["planned_blocks"]:
                raise SystemExit("the selected Sobel graph schedule did not finish on this physical pair")


if __name__ == "__main__":
    main()
