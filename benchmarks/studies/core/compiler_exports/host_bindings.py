"""Measure C export, native compilation and binding as a host signature grows."""
import argparse
import json
import os
from pathlib import Path
import random
import sys
import tempfile

from benchmarks.build import command, revision
from benchmarks.catalog import MODULE, ROOT
from benchmarks.measure import host, orders, summarize
from benchmarks.studies.core.compiler_exports.package_graphs import measure
from benchmarks.studies.core.optimizer.probe import collect, text_bytes


def source(work, objects, views):
    (work / "vive.toml").write_text("""[package]
language = "1"
name = "counters"
version = "1"

[[exports]]
procedures = ["accumulate"]
bound_calls = true
""")
    params = ["edit dst:Counter", "src:ref<Counter>"]
    for (writes, reads), mutable, shared in [
        (objects, "Counter", "ref<Counter>"), (views, "mutbytes", "bytes")
    ]:
        for i in range(writes + reads):
            name = f"p{len(params)}"
            params.append(f"edit {name}:{mutable}" if i < writes else f"{name}:{shared}")
    (work / "lib.vive").write_text(f"""places: word
pub record Counter repr C value:word derive copy forget
pub fn accumulate({", ".join(params)})
  dst.value = dst.value +% src.value
""")


def build(args, work, core, out):
    emit = [sys.executable, core / "tools/packages/build.py", "emit", work,
            "--cache", out / "cache", "-o", out / "src"]
    stats, clock = measure(emit, dict(os.environ, VIVE_PACKAGE_CORE=str(core / ".lake/build/bin/packageCore")))
    [unit] = stats["units"]
    src, obj = out / "src" / unit, out / "entry.o"
    flags = ["-O3", *args.flag, "-I", core / "runtime"]
    cc = collect([args.cc, *flags, "-std=c11", "-c", src, "-o", obj], out, out / "compiler.log", True)
    command([args.cxx, *flags, "-std=c++20", "-I", src.parent, "-I", MODULE / "native",
             f"-DOBJECTS={2 + sum(args.extra_objects)}", f"-DVIEWS={sum(args.views)}",
             Path(__file__).with_suffix(".cpp"), obj, "-o", out / "client"])
    return dict(revision=revision(core), emit_cpu_ms=clock["cpu_seconds"] * 1000,
                emitted_c_bytes=src.stat().st_size, compile_cpu_ms=cc["cpu_ms"], text_bytes=text_bytes(obj))


def run(args, work):
    source(work, args.extra_objects, args.views)
    cores = {"after": args.core}
    if args.before_core:
        cores["before"] = args.before_core
    builds = {arm: build(args, work, core.resolve(), work / arm) for arm, core in cores.items()}
    blocks = {}
    rng = random.Random(args.seed)
    for order in orders(cores, args.blocks, rng):
        seed = rng.getrandbits(32)
        samples = {}
        for arm in order:
            lines = command([work / arm / "client", seed, args.calls])
            for line in lines.splitlines():
                layout, ns = line.split()
                samples.setdefault(layout, {})[arm] = int(ns)
        for layout, times in samples.items():
            blocks.setdefault(layout, []).append(dict(seed=seed, ns=times))
    return dict(builds=builds, blocks=blocks,
                binding={layout: summarize(rows, cores, args.calls, 1) for layout, rows in blocks.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=ROOT / "core")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--extra-objects", nargs=2, type=int, metavar=("WRITERS", "READERS"), default=[20, 8])
    parser.add_argument("--views", nargs=2, type=int, metavar=("WRITERS", "READERS"), default=[8, 8])
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--flag", action="append", default=[])
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--blocks", type=int, default=12)
    parser.add_argument("--calls", type=int, default=4096)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        result = dict(host=host(args.cpu), seed=args.seed, calls=args.calls, flags=args.flag,
                      cc=command([args.cc, "--version"]).splitlines()[0],
                      cxx=command([args.cxx, "--version"]).splitlines()[0],
                      objects=[1 + n for n in args.extra_objects], views=args.views,
                      **run(args, Path(work)))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
