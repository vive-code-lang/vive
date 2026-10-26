"""Compare the reserved Vive map with Rust using either the same table or std HashMap."""
import argparse
import os
from pathlib import Path
import random
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bench import CFLAGS, MASK, WORK, balanced_orders, host, output, record, run, summarize
from containers import RUSTFLAGS, build, oracle


def build_matched(runtime, out):
    root = out / "rust-matched"
    root.mkdir(exist_ok=True)
    run("rustc", *RUSTFLAGS, HERE / "map.rs", "-o", root / "libmatched.a")
    emitted = (out / "vive/map_reserved/collection.c").read_text()
    slots = re.search(r"uint64_t words\[(\d+)\];", emitted)[1]
    for name, path in [("adapter", HERE / "adapter.c"), ("clock", WORK / "collection-clock.c"),
                       ("runtime", runtime / "runtime.c")]:
        run("clang", *CFLAGS, "-std=c11", "-I", runtime, f"-DSLOTS={slots}", "-c", path,
            "-o", root / (name + ".o"))
    exe = root / "run"
    run("clang", "-Wl,--gc-sections", root / "clock.o", root / "adapter.o", root / "libmatched.a",
        root / "runtime.o", "-pthread", "-ldl", "-lm", "-o", exe)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--records", type=Path)
    parser.add_argument("--cycles", type=int, default=4)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    binaries = {}
    for label, compiler in [("vive", args.compiler), ("rust", None)]:
        build(label, compiler, args.runtime, out, cases=["map_reserved"])
        binaries[label] = out / label / "map_reserved/run"
    binaries["rust-matched"] = build_matched(args.runtime, out)
    os.sched_setaffinity(0, {args.cpu})
    expected = {n: oracle("map_reserved", n) for n in (32, 65536)}

    def sample(name, n, calls, deny=0):
        ok, digest, ns = map(int, output(binaries[name], str(n), str(calls), str(deny)).split())
        assert (ok, digest) == ((0, MASK) if deny else (1, expected[n])), (name, n, deny)
        return ns

    for name in binaries:
        for n in expected:
            sample(name, n, 3)
            if name != "rust":
                sample(name, n, 1, deny=1)
    timings = []
    orderings = balanced_orders(list(binaries))
    rng = random.Random(82481)
    for cycle in range(args.cycles):
        rng.shuffle(orderings)
        for j, order in enumerate(orderings):
            for pos, name in enumerate(order):
                ns = sample(name, 65536, 4)
                timings.append(dict(case="map_reserved", trial=cycle * len(orderings) + j, position=pos,
                                    method=name, calls=4, elapsed_ns=ns))
    summary = summarize(["map_reserved"], binaries, timings, "vive")
    report = host(args.cpu)
    report.update(rustflags=RUSTFLAGS, compiler_revision=args.revision, n=65536, cycles=args.cycles,
                  scope=__doc__, case="reserve up front; all normal allocations, accesses and destruction timed",
                  standard_control="bench/collections/containers.rs::run_map_reserved",
                  matched_control="map.rs with adapter.c; growth is unreachable in the reserved workload",
                  c_standard="c11", link_flags=["-Wl,--gc-sections", "-pthread", "-ldl", "-lm"],
                  summary=summary, timings=timings)
    record(out, args.records, "reserved-map-linux", report)


if __name__ == "__main__":
    main()
