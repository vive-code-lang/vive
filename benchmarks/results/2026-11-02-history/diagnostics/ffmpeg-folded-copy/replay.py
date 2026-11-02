#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare the checked FFmpeg copy workers at matched Linux ELF entry offsets."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ARMS = ("before", "after", "repair")
OFFSETS = (0, 16, 32, 48)
CLIENTS = ("imx-klv-write", "cyuv-raw", "mjpeg-scan", "jls-scan-ilv0",
           "fieldorder-copy352", "fieldorder-down352", "fieldorder-up1920", "fieldorder-down1920",
           "vflip-bayer-352", "vflip-bayer-1920", "png-none")
COLUMNS = ("kernel", "shape", "entry_offset", "block", "arm", "nanoseconds", "calls", "checksum")


def restore_copy(before, after):
    """Keep the post worker's scalar fallback and all other checked operations."""
    fast, = (line for line in before.splitlines() if "vv_copy_disjoint(" in line)
    label = fast.split(":", 1)[0]
    fallback = label + ": " + fast.rsplit(" } ", 1)[1]
    if after.count(fallback) != 1:
        raise ValueError("this compiled pair does not have the measured missing copy shortcut")
    return after.replace(fallback, fast)


def build_driver(product, kernel, output):
    native = Path(product["driver"]).parent
    inputs = Path(product["inputs"])
    commands = json.loads((native / "commands.json").read_text())
    repaired = output / "repair.c"
    repaired.write_text(restore_copy((inputs / "before.c").read_text(), (inputs / "after.c").read_text()))
    compile_c = next(cmd.copy() for cmd in commands if cmd[-1] == str(native / "after.o") and "-c" in cmd)
    compile_c[compile_c.index("-c") + 1] = str(repaired)
    compile_c[-1] = str(output / "repair.o")
    subprocess.run(compile_c, check=True)

    compile_driver = next(cmd.copy() for cmd in commands if cmd[-1] == product["driver"])
    main = next(i for i, arg in enumerate(compile_driver) if arg.endswith("/driver.cpp"))
    if kernel == "video_backptr":
        compile_driver[main] = str(HERE / "backptr.cpp")
        compile_driver.remove(str(inputs / "workload.cpp"))
    else:
        compile_driver[main] = str(HERE / "workload.cpp")
    driver = output / "driver"
    compile_driver[-1] = str(driver)
    subprocess.run(compile_driver, check=True)

    objects = {arm: (output if arm == "repair" else native) / (arm + ".o") for arm in ARMS}
    link_variants(compile_c[0], objects, output)
    return driver


def link_variants(cc, objects, output):
    assembly, padding = output / "padding.S", output / "padding.o"
    for offset in OFFSETS:
        assembly.write_text(f'.text\n.fill {offset},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
        subprocess.run([cc, "-c", assembly, "-o", padding], check=True)
        for arm, obj in objects.items():
            subprocess.run([cc, "-shared", "-nostartfiles", "-Wl,--section-start=.text=0x2000",
                            "-Wl,-z,now", padding, obj, "-o", output / f"{arm}-{offset}.so"], check=True)


def call_counts(matrix, cases):
    if matrix:
        with (gzip.open if matrix.suffix == ".gz" else open)(matrix, "rt") as stream:
            results = json.load(stream)["results"]
        return {(row["kernel"], row["shape"]): max(32, results[row["name"]]["calls_per_sample"] // 8)
                for row in cases}
    with gzip.open(HERE / "samples.tsv.gz", "rt") as stream:
        return {(row["kernel"], row["shape"]): int(row["calls"])
                for row in csv.DictReader(stream, delimiter="\t")}


def summarize(samples):
    cells, checksums = {}, {}
    for kernel, shape, offset, block, arm, ns, calls, checksum in samples:
        key = (kernel, shape, int(offset), int(block))
        cells.setdefault(key, {})[arm] = int(ns) / int(calls)
        checksums.setdefault((kernel, shape, int(block)), set()).add(checksum)
    if any(len(digests) != 1 for digests in checksums.values()):
        raise ValueError("an arm or entry offset produced a different workload checksum")
    result = []
    for kernel, shape, offset in sorted({key[:3] for key in cells}):
        pairs = [values for key, values in cells.items() if key[:3] == (kernel, shape, offset)]
        result.append({"kernel": kernel, "shape": shape, "offset": offset, "blocks": len(pairs),
                       "post_pre": median(p["after"] / p["before"] for p in pairs),
                       "repair_pre": median(p["repair"] / p["before"] for p in pairs),
                       "ns_per_call": {arm: median(p[arm] for p in pairs) for arm in ARMS}})
    return result


def experiment(build, output, matrix=None, smoke=False):
    cases = [row for row in build["cases"] if row["name"] in CLIENTS]
    if {row["name"] for row in cases} != set(CLIENTS):
        raise ValueError("the native build needs all eleven FFmpeg client profiles")
    counts = call_counts(matrix, cases)
    samples = []
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-copy-") as temp:
        for kernel in dict.fromkeys(["video_backptr", *(row["kernel"] for row in cases)]):
            folder = Path(temp) / kernel
            folder.mkdir()
            product = build["products"][kernel]
            driver = build_driver(product, kernel, folder)
            quick = ["--smoke"] if smoke else []
            if kernel == "video_backptr":
                raw = subprocess.check_output([driver, folder, *quick], text=True)
                for line in raw.splitlines():
                    back, length, *data = line.split("\t")
                    samples.append([kernel, f"{back}x{length}", *data])
            else:
                for row in (r for r in cases if r["kernel"] == kernel):
                    calls = 32 if smoke else counts[kernel, row["shape"]]
                    raw = subprocess.check_output([driver, folder, kernel, row["shape"], str(calls), *quick],
                                                  cwd=product["inputs"], text=True)
                    samples.extend(line.split("\t") for line in raw.splitlines())
    summary = {"smoke": smoke, "cpu_affinity": sorted(os.sched_getaffinity(0)),
               "seeds": [20261102] if smoke else [20261102, 7112026], "rows": summarize(samples)}
    output.mkdir(parents=True, exist_ok=True)
    with gzip.open(output / "samples.tsv.gz", "wt") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        writer.writerows(samples)
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Verified outputs and paired checksums across {len(samples)} samples")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="native Linux suite build directory containing build.json")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--matrix", type=Path, help="use this stock matrix's call counts instead of the retained counts")
    parser.add_argument("--cpu", type=int, help="pin this diagnostic to a CPU outside any active stock run")
    parser.add_argument("--smoke", action="store_true", help="qualify every arm and placement with one 32-call block")
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("the placement comparison uses Linux ELF linking and fork")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    build = json.loads((args.build / "build.json").read_text())
    experiment(build, args.output, args.matrix, args.smoke)


if __name__ == "__main__":
    main()
