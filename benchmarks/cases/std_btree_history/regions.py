"""Measure the original ordered-map mutable iterator open/edit/close interval."""
import argparse
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, module

ARMS = ("vive", "rust", "cpp")
APIS = ("pairs", "values", "range")
DIRECTIONS = ("forward", "mixed")
HOOKS = """#include <stdbool.h>
#include <stdint.h>
extern void tree_start(void), tree_stop(void);
bool mutate_clock_begin(uint64_t mark) { (void)mark; tree_start(); return true; }
bool mutate_clock_end(uint64_t mark) { (void)mark; tree_stop(); return true; }
"""


def build(args, work):
    source = ROOT / "core/bench/btree-order"
    sys.path.insert(0, str(source))
    digest = module("historical_mutate_clock", source / "mutate_perf.py").digest
    native = module("ordered_native_tools", ROOT / "benchmarks/studies/runtime/common.py").Native(args.compiler.parents[3], work, args)
    x86 = platform.machine().lower() in ("x86_64", "amd64")
    cflags = ["-march=x86-64-v3"] if x86 else []
    rflags = ["-Ctarget-cpu=x86-64-v3"] if x86 else []
    clock_flags = ["-Dvive_measure_map=vive_measure_forward", "-Dvive_measure_set=vive_measure_mixed", *cflags]
    if sys.platform == "darwin":
        clock_flags.append("-D_DARWIN_C_SOURCE")
    driver = native.object(ROOT / "core/bench/btree-retain/cost.c", "driver", flags=clock_flags)
    hooks = work / "hooks.c"
    hooks.write_text(HOOKS)
    original = source / "mutate_cost.vive"
    bodies = [native.object(native.export("measure_" + direction, original, "mutate_word_" + direction, grants=[original]),
                            direction, flags=cflags) for direction in DIRECTIONS]
    vive = native.link("vive-region", [driver, *bodies, native.object(hooks, "hooks", flags=cflags)])
    cpp = native.link("cpp-region", [driver, native.object(source / "mutate_cost.cpp", "cpp-body", cpp=True, flags=cflags)], cpp=True)
    rust = native.link("rust-region", [driver, native.rust_library(source / "mutate_cost.rs", "rust-body", flags=rflags)])
    return native, digest, {"vive": vive, "rust": rust, "cpp": cpp}, {"c": cflags, "rust": rflags}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=os.getenv("NATIVE_C", ROOT / "core/.lake/build/bin/nativeC"))
    parser.add_argument("--cc", default=os.getenv("CC", "clang"))
    parser.add_argument("--cxx", default=os.getenv("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    parser.add_argument("--size", type=int, default=4096, help="number of resident key/value pairs")
    parser.add_argument("--calls", type=int, default=8, help="complete map histories per block")
    parser.add_argument("--blocks", type=int, default=3, help="balanced block count; zero checks digests only")
    args = parser.parse_args()
    args.compiler = args.compiler.resolve()
    if args.size < 2 or args.calls < 1 or args.blocks < 0:
        parser.error("size must be at least two, calls positive, and blocks nonnegative")
    with tempfile.TemporaryDirectory(prefix="vive-ordered-mutable-region-") as directory:
        native, digest, binaries, flags = build(args, Path(directory).resolve())

        def observe(arm, n, limit, api, mixed, calls, expected):
            result, ns = map(int, native.run([binaries[arm], n, limit, api, mixed, calls]).stdout.split())
            assert result == (expected * calls) % (1 << 64)
            return ns

        cases = list(itertools.product(range(2), range(3), (1, args.size + 1)))
        for mixed, api in itertools.product(range(2), range(3)):
            for arm in ARMS:
                observe(arm, 0, 0, api, mixed, 1, digest(0, 0, api, mixed))
        for mixed, api, limit in cases:
            expected = digest(args.size, limit, api, mixed)
            for arm in ARMS:
                observe(arm, args.size, limit, api, mixed, 1, expected)
        rows = []
        for index, (mixed, api, limit) in enumerate(cases):
            expected = digest(args.size, limit, api, mixed)
            samples, ratios = [], {"vive_over_rust": [], "vive_over_cpp": []}
            for block in range(args.blocks):
                offset = (block + index) % len(ARMS)
                order = list(ARMS[offset:] + ARMS[:offset])
                if block // len(ARMS) % 2:
                    order.reverse()
                elapsed = {arm: observe(arm, args.size, limit, api, mixed, args.calls, expected) for arm in order}
                assert min(elapsed.values()) > 0
                samples.append({"block": block, "order": order, "elapsed_ns": elapsed})
                ratios["vive_over_rust"].append(elapsed["vive"] / elapsed["rust"])
                ratios["vive_over_cpp"].append(elapsed["vive"] / elapsed["cpp"])
            rows.append({"direction": DIRECTIONS[mixed], "api": APIS[api], "limit": limit, "digest": expected,
                         "samples": samples, "median_paired_ratio": {k: statistics.median(v) for k, v in ratios.items() if v}})
        print(json.dumps({"region": "open mutable iterator, edit and restore each visited entry, close iterator",
                          "issuer": str(args.compiler), "host": platform.machine(), "flags": flags,
                          "link_layout": "clock-first", "clock": "CLOCK_MONOTONIC_RAW", "size": args.size,
                          "calls_per_block": args.calls, "blocks": args.blocks, "cases": rows}))


if __name__ == "__main__":
    main()
