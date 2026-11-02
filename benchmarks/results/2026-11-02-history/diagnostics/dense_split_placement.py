#!/usr/bin/env python3
"""Replay the dense 257-word split with matched buffers and original or common Mach-O layouts."""
import argparse
from collections import defaultdict
import gzip
import json
import os
from pathlib import Path
import random
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

KERNEL = "std_slice_split_word"
DIGEST = 3404203879467375240
SYMBOL = "vive_bench_std_slice_split_word"


def run(args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs)


def link_workers(product, directory):
    arms = product["arms"]
    native = Path(product["driver"]).parent
    commands = json.loads((native / "commands.json").read_text())
    libraries = {arm: Path(arms[arm]["library"]) for arm in ("before", "after")}
    # The link name is held fixed, including its length in the Mach-O load commands.
    common = directory / "worker.dylib"
    for layout, runtime in (("post", "after"), ("pre", "before")):
        for arm in ("before", "after"):
            cmd = next(c for c in commands if "-dynamiclib" in c and c[-1] == str(libraries[arm]))
            cmd = [str(native / "after-clock.o") if s.endswith(f"/{arm}-clock.o") else
                   str(native.parent / f"runtime-{runtime}.o") if s.endswith(f"/runtime-{arm}.o") else
                   str(common) if s == cmd[-1] else s for s in cmd]
            run(cmd)
            label = f"{layout}_layout_{arm}"
            libraries[label] = directory / f"{label}.dylib"
            shutil.copyfile(common, libraries[label])
    identities = {
        "kernel_objects": (native / "before.o").read_bytes() == (native / "after.o").read_bytes(),
        "clock_objects": (native / "before-clock.o").read_bytes() == (native / "after-clock.o").read_bytes(),
        **{f"{layout}_layout_complete_libraries": libraries[f"{layout}_layout_before"].read_bytes()
           == libraries[f"{layout}_layout_after"].read_bytes() for layout in ("pre", "post")}}
    if not all(identities.values()):
        raise RuntimeError(f"frozen objects or common links differ: {identities}")
    entries = {}
    for label, path in libraries.items():
        names = {line.split()[-1]: line.split()[0] for line in run(["nm", "-n", path]).splitlines()}
        entries[label] = {n: names["_" + n] for n in (SYMBOL, "slice_clock_begin", "slice_clock_end")}
    return libraries, identities, entries


def native_samples(product, libraries, processes, blocks, calls, rng):
    rows = []
    for index in range(processes):
        order = list(libraries)
        rng.shuffle(order)
        for label in order:
            lines = run([product["driver"], "dense", libraries[label], SYMBOL, "--stream"],
                        input="".join(f"{calls} {n}\n" for n in range(blocks))).splitlines()
            ticks = []
            for line in lines:
                ns, digest = map(int, line.split())
                if ns <= 0 or digest != (DIGEST * calls) % (1 << 64):
                    raise RuntimeError(f"{label}: stock result {line}")
                ticks.append(ns)
            rows.append([index, label, ticks])
    return rows


def matched_samples(libraries, directory, processes, blocks, calls, rng):
    source = Path(__file__).with_suffix(".c")
    interpose, driver = directory / "buffer.dylib", directory / "driver"
    clang = ["clang", "-O3", "-std=c11", "-D_DARWIN_C_SOURCE"]
    run([*clang, "-DDENSE_INTERPOSE", "-dynamiclib", source, "-o", interpose])
    run([*clang, source, "-o", driver])
    env = dict(os.environ, DYLD_INSERT_LIBRARIES=str(interpose))
    rows = []
    for index in range(processes):
        seed = rng.randint(1, (1 << 32) - 1)
        raw = run([driver, str(seed), str(blocks), str(calls), *libraries.values()], env=env)
        samples, entries, buffers, stacks = [], {}, {}, set()
        for line in raw.splitlines():
            offset, block, slot, arm, pc, buf, stack, ticks, count, acquired = line.split()
            entries[arm] = pc
            buffers[int(offset)] = buf
            stacks.add(stack)
            samples.append([int(offset), int(block), int(slot), arm, int(ticks)])
            if int(count) != calls or int(acquired) != calls + 64:
                raise RuntimeError("worker did not use the matched buffer for every query")
        if len(stacks) != 1 or len(buffers) != 12 or entries["same_address"] != entries["post_layout_before"]:
            raise RuntimeError("paired storage or same-address alias changed")
        rows.append({"seed": seed, "entry_addresses": entries, "buffers": buffers,
                     "stack": stacks.pop(), "samples": samples})
    return rows


def summarize(stock, matched, calls):
    pairs = {
        "original_after_over_before": ("after", "before"),
        "post_layout_after_over_before": ("post_layout_after", "post_layout_before"),
        "pre_layout_after_over_before": ("pre_layout_after", "pre_layout_before"),
        "before_kernel_post_over_pre_layout": ("post_layout_before", "pre_layout_before"),
        "after_kernel_post_over_pre_layout": ("post_layout_after", "pre_layout_after"),
        "same_address_over_post_layout_before": ("same_address", "post_layout_before"),
    }
    def stats(processes):
        samples = defaultdict(list)
        ratios = {}
        for group in (group for process in processes for group in process):
            for a, values in group.items():
                samples[a].extend(v / calls for v in values)
        rng = random.Random(1847)
        for name, (left, right) in pairs.items():
            clusters = [[median(group[left]) / median(group[right]) for group in process
                         if left in group and right in group] for process in processes]
            values = [v for cluster in clusters for v in cluster]
            if values:
                # A process owns all twelve buffer placements. Keep those observations together.
                resamples = sorted(median(v for cluster in rng.choices(clusters, k=len(clusters))
                                          for v in cluster) for _ in range(4096))
                ratios[name] = {"median": median(values), "min": min(values), "max": max(values),
                                "process_bootstrap_95": [resamples[102], resamples[3993]]}
        return {"median_ns_per_arm": {a: median(v) for a, v in samples.items()},
                "fraction_below_250_ns": {a: sum(x < 250 for x in v) / len(v) for a, v in samples.items()},
                "paired_ratio": ratios}
    original = defaultdict(dict)
    for index, label, ticks in stock:
        original[index][label] = ticks
    resident = []
    for process in matched:
        offsets = defaultdict(lambda: defaultdict(list))
        for offset, _, _, label, ticks in process["samples"]:
            offsets[offset][label].append(ticks)
        resident.append(list(offsets.values()))
    return {"fresh_stock_process_sets": stats([[g] for g in original.values()]),
            "matched_process_buffer_pairs": stats(resident)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", required=True, type=Path, help="stock Mach-O build directory")
    parser.add_argument("--output", required=True, type=Path, help="JSON or JSON.gz evidence")
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    build = json.loads((args.built.resolve() / "build.json").read_text())
    product = build["products"][KERNEL]
    processes, blocks, calls = (2, 2, 32) if args.smoke else (11, 9, 512)
    seed = 271828
    rng = random.Random(seed)
    with TemporaryDirectory(prefix="vive-dense-placement-") as tmp:
        directory = Path(tmp)
        libraries, identities, entries = link_workers(product, directory)
        stock = native_samples(product, libraries, processes, blocks, calls, rng)
        matched = matched_samples(libraries, directory, processes, blocks, calls, rng)
    summary = summarize(stock, matched, calls)
    result = {"suite_revision": build["manifest"]["suite_revision"], "seed": seed,
              "hardware": run(["sysctl", "-n", "machdep.cpu.brand_string"]).strip(),
              "kernel": KERNEL, "words": 257, "digest": DIGEST, "calls": calls, "blocks": blocks,
              "process_sets": processes, "byte_identities": identities, "file_offsets": entries,
              "stock_samples": stock, "matched_samples": matched, "summary": summary}
    if args.output.suffix == ".gz":
        with gzip.open(args.output, "wt") as output:
            json.dump(result, output, separators=(",", ":"))
    else:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
