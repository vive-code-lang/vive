"""Benchmark the generated POSIX batch host and the previously measured native applications."""

import argparse
import csv
import itertools
import os
from pathlib import Path
import random
import re
import signal
from statistics import median
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "pipeline")]
from pipeline import run as pipeline


APPS = ("colang-host", "colang", "cpp-app", "rust-app")


def output(*args):
    return subprocess.check_output(args, text=True)


def build(out):
    pipeline.build(out)
    subprocess.run(["lake", "build", "hostC"], cwd=ROOT, check=True)
    with (out / "host.c").open("w") as f:
        subprocess.run([ROOT / ".lake/build/bin/hostC"], stdout=f, check=True)
    opts = ["-std=c11", "-O3", "-march=x86-64-v3", "-ffunction-sections", "-fdata-sections",
            "-fno-pic", "-fno-pie", "-pthread", "-I", HERE]
    for source, obj in ((out / "host.c", "host.o"), (HERE / "adapter.c", "adapter.o")):
        subprocess.run(["clang", *opts, "-c", source, "-o", out / obj], check=True)
    subprocess.run(["clang", "-static", "-pthread", "-fuse-ld=bfd", "-Wl,--gc-sections,--build-id=none",
                    "host.o", "adapter.o", "colang.o", "-o", APPS[0]], cwd=out, check=True)
    exe = out / APPS[0]
    header = output("readelf", "-ld", exe)
    if "INTERP" in header or "(NEEDED)" in header:
        raise ValueError("generated host was dynamically linked")
    size = int(re.search(r" (\w+) T colang_index$", output("nm", "-S", exe), re.M)[1], 16)
    text = int(re.search(r"^\.text\s+(\d+)", output("size", "-A", exe), re.M)[1])
    subprocess.run(["strip", "--strip-all", exe], check=True)
    with (out / "sizes.tsv").open("a") as f:
        f.write(f"{APPS[0]}\t{size}\t{text}\t{exe.stat().st_size}\n")
    with (out / "objects.tsv").open("w") as f:
        f.write("object\ttext_section_bytes\n")
        for obj in ("host.o", "adapter.o", "colang.o", "driver.o"):
            sections = re.findall(r"^\.text(?:\.[^\s]+)?\s+(\d+)", output("size", "-A", out / obj), re.M)
            f.write(f"{obj}\t{sum(map(int, sections))}\n")


def measure(out, cpus):
    expected, count, entries = pipeline.corpus(out)
    groups = list(itertools.product((1, len(cpus)), (1, 4)))
    orders = {g: list(itertools.permutations(APPS)) for g in groups}
    rng = random.Random(25290)
    for g in groups:
        rng.shuffle(orders[g])
    with (out / "timings.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["block", "workers", "passes", "ordinal", "exe", "stage_ns", "process_ns"])
        for block in range(len(orders[groups[0]])):
            rng.shuffle(groups)
            for workers, passes in groups:
                os.sched_setaffinity(0, set(cpus[:workers]))
                for rank, name in enumerate(orders[workers, passes][block]):
                    clock = time.perf_counter_ns()
                    metrics = subprocess.check_output([out / name, out / "input.batch", out / "output.index",
                                                       str(workers), str(passes)], timeout=30)
                    wall = time.perf_counter_ns() - clock
                    stage, calls, stored = map(int, metrics.split())
                    if (calls, stored) != (count * passes, entries) or (out / "output.index").read_bytes() != expected:
                        raise ValueError(f"index mismatch: {name}, {workers} workers, {passes} passes")
                    w.writerow([block, workers, passes, rank, name, stage, wall])


def summarize(path):
    with path.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for workers, passes in sorted({(r["workers"], r["passes"]) for r in rows}):
        group = [r for r in rows if (r["workers"], r["passes"]) == (workers, passes)]
        for metric in ("stage_ns", "process_ns"):
            ns = {name: [int(r[metric]) for r in group if r["exe"] == name] for name in APPS}
            print(workers, passes, metric, "ms", *[round(median(v) / 1e6, 3) for v in ns.values()])
            for name in APPS[1:]:
                ratios = sorted(a / b for a, b in zip(ns[APPS[0]], ns[name]))
                print(name, "generated/reference median [central 20/24]",
                      *(round(x, 3) for x in (median(ratios), ratios[2], ratios[-3])))


def interrupt(out, cpus):
    os.sched_setaffinity(0, set(cpus))
    previous_index = b"previous complete index"
    dest = out / "interrupted.index"
    with (out / "signals.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["trial", "signal", "threads_at_signal", "exit", "previous_index_preserved", "signal_to_exit_us"])
        for trial, sig in itertools.product(range(3), (signal.SIGINT, signal.SIGTERM)):
            dest.write_bytes(previous_index)
            child = subprocess.Popen([out / APPS[0], out / "input.batch", dest, str(len(cpus)), "10000"],
                                     stdout=subprocess.PIPE)
            try:
                deadline = time.monotonic() + 5
                while time.monotonic() < deadline and child.poll() is None:
                    state = Path(f"/proc/{child.pid}/status").read_text()
                    threads = int(re.search(r"^Threads:\s+(\d+)", state, re.M)[1])
                    if threads == len(cpus):
                        break
                    time.sleep(0.001)
                else:
                    raise RuntimeError("worker team did not start")
                start = time.perf_counter_ns()
                child.send_signal(sig)
                stdout, _ = child.communicate(timeout=5)
                micros = (time.perf_counter_ns() - start) // 1000
                preserved = dest.read_bytes() == previous_index
                if child.returncode != 3 or stdout or not preserved:
                    raise ValueError(f"cancellation failed: {child.returncode}, stdout={stdout!r}")
                w.writerow([trial, sig.name, threads, child.returncode, int(preserved), micros])
            finally:
                if child.poll() is None:
                    child.kill()
                    child.wait()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--cpus", nargs=4, type=int, default=[42, 44, 46, 40])
    p.add_argument("--build-only", action="store_true")
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    build(out)
    if not args.build_only:
        measure(out, args.cpus)
        summarize(out / "timings.tsv")
        interrupt(out, args.cpus)
