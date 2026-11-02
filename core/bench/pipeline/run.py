"""Build and time complete static frame indexers on Linux x86-64."""

import argparse
import csv
from collections import Counter
import os
from pathlib import Path
import random
import re
import statistics
import struct
import subprocess
import time
from boundary import expected as frame_index, validate


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
APPS = ("vive", "cpp-kernel", "rust-kernel", "cpp-app", "rust-app")
U32 = struct.Struct("<I")


def build(out):
    def run(*cmd):
        subprocess.run(cmd, cwd=out, check=True)

    subprocess.run(["lake", "build", "pipelineC"], cwd=ROOT, check=True)
    with (out / "index.c").open("w") as f:
        subprocess.run([ROOT / ".lake/build/bin/pipelineC"], stdout=f, check=True)
    flags = ["-O3", "-march=x86-64-v3", "-ffunction-sections", "-fdata-sections", "-fno-pic", "-fno-pie"]
    rust = ["rustc", "--edition=2021", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort",
            "-Ccodegen-units=1", "-Crelocation-model=static"]
    link = ["-static", "-pthread", "-fuse-ld=bfd", "-Wl,--gc-sections,--build-id=none"]
    run("clang", "-std=c11", *flags, "-c", HERE / "driver.c", "-o", "driver.o")
    run("clang", "-std=c11", *flags, "-c", "index.c", "-o", "vive.o")
    run("clang++", "-std=c++20", *flags, "-fno-exceptions", "-fno-rtti", "-c",
        HERE / "kernels.cpp", "-o", "cpp.o")
    run(*rust, "--crate-type=lib", "--emit=obj", HERE / "kernels.rs", "-o", "rust.o")
    for exe, obj in zip(APPS[:3], ("vive.o", "cpp.o", "rust.o")):
        run("clang", *link, "driver.o", obj, "-o", exe)
        run("clang", "-shared", "-nostdlib", "-Wl,-z,defs", obj, "-o", exe + ".so")
    samples = validate([out / (exe + ".so") for exe in APPS[:3]])
    print(f"{samples} direct ABI cases per implementation")
    run("clang++", "-std=c++20", *flags, *link,
        HERE / "host.cpp", "cpp.o", "-o", "cpp-app")
    run(*rust, "-Ctarget-feature=+crt-static", "-Clinker=clang", "-Clink-arg=-fuse-ld=bfd",
        "-Clink-arg=-Wl,--gc-sections,--build-id=none", "-Clink-arg=-no-pie",
        "-Clink-arg=rust.o", HERE / "host.rs", "-o", "rust-app")
    with (out / "sizes.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["exe", "kernel_bytes", "text_bytes", "stripped_executable_bytes"])
        for exe in APPS:
            path = out / exe
            syms = subprocess.check_output(["nm", "-S", path], text=True)
            size = int(re.search(r" (\w+) T vive_index$", syms, re.M)[1], 16)
            sections = subprocess.check_output(["size", "-A", path], text=True)
            text = int(re.search(r"^\.text\s+(\d+)", sections, re.M)[1])
            elf = subprocess.check_output(["readelf", "-ld", path], text=True)
            if "INTERP" in elf or "(NEEDED)" in elf:
                raise ValueError(f"{exe} was dynamically linked")
            run("strip", "--strip-all", exe)
            w.writerow([exe, size, text, path.stat().st_size])


def corpus(out, job_count=1024, widths=(1, 7, 23, 79, 251, 769, 2047, 4093)):
    rng = random.Random(70031)
    jobs = []
    for i in range(job_count):
        kind = i % 16
        n = rng.choice(widths)
        if kind == 0: n = 0
        packet = bytearray()
        for j in range(n):
            width = rng.randrange(128, 256) if j % 23 == 0 else rng.randrange(16)
            if kind in (5, 6) and j == n - 1: width = max(1, width)
            packet.append(width)
            packet.extend(rng.randbytes(width))
        if kind in (1, 3): packet = bytearray([255, 19, 73])
        if kind in (5, 6): del packet[-1]
        capacity = {2: 0, 3: 0, 4: n // 2, 6: n - 1, 7: n - 1}.get(kind, n + i % 3)
        jobs.append((packet, capacity))
    rng.shuffle(jobs)
    image = bytearray(U32.pack(len(jobs)))
    expected = bytearray(U32.pack(len(jobs)))
    entries = 0
    outcomes = Counter()
    for packet, capacity in jobs:
        image.extend(struct.pack("<II", len(packet), capacity))
        image.extend(packet)
        status, offset, starts = frame_index(packet, capacity)
        expected.extend(struct.pack("<III", status, len(starts), offset))
        expected.extend(struct.pack(f"<{len(starts)}I", *starts))
        outcomes[status] += 1
        entries += len(starts)
    (out / "input.batch").write_bytes(image)
    print(f"{len(jobs)} jobs, {len(image)} input B, {len(expected)} output B, {entries} entries, outcomes={outcomes}")
    return expected, len(jobs), entries


def measure(out, cpus):
    expected, count, entries = corpus(out)
    index = out / "output.index"
    rng = random.Random(47003)
    groups = [(workers, passes) for workers in (1, len(cpus)) for passes in (1, 4)]
    order = {}
    times = {}
    with (out / "timings.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["block", "workers", "passes", "ordinal", "exe", "stage_ns", "process_ns"])
        # Each executable occupies every position equally often in each group.
        for block in range(15):
            rng.shuffle(groups)
            for workers, passes in groups:
                os.sched_setaffinity(0, set(cpus[:workers]))
                images = APPS if passes == 1 else APPS[:3]
                key = (workers, passes)
                if block % len(images) == 0:
                    seq = rng.sample(images, len(images))
                    rotations = [seq[i:] + seq[:i] for i in range(len(seq))]
                    rng.shuffle(rotations)
                    order[key] = rotations
                for rank, exe in enumerate(order[key][block % len(images)]):
                    clock = time.perf_counter_ns()
                    metrics = subprocess.check_output([out / exe, out / "input.batch", index,
                                                       str(workers), str(passes)])
                    wall = time.perf_counter_ns() - clock
                    stage, calls, result_count = map(int, metrics.split())
                    if (calls, result_count) != (passes * count, entries) or index.read_bytes() != expected:
                        raise ValueError(f"index mismatch: {exe}, {workers} workers, {passes} passes")
                    w.writerow([block, workers, passes, rank, exe, stage, wall])
                    times.setdefault((workers, passes, exe), []).append((stage, wall))
    for k, v in sorted(times.items()):
        print(*k, "median stage and elapsed ms", *(round(statistics.median(s) / 1e6, 3) for s in zip(*v)))
        if k[2] != "vive":
            ref = times[(k[0], k[1], "vive")]
            for i, metric in enumerate(("stage", "process")):
                ratios = sorted(a[i] / b[i] for a, b in zip(ref, v))
                print(metric, "Vive/reference median [central 11 of 15]",
                      *(round(x, 3) for x in (statistics.median(ratios), ratios[2], ratios[-3])))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--cpus", nargs=4, type=int, required=True, help="four distinct available physical cores")
    args = p.parse_args()
    destination = args.out.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    build(destination)
    measure(destination, args.cpus)
