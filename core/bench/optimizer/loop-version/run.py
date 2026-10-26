"""Compare complete calls on two already-owned buffers, including partial failures."""
import argparse
import os
from pathlib import Path
import random
import re

from check import CC, EQUALITY, HERE, MASK, build, build_frame, verify_all, verify_frame, with_header
from bench import CFLAGS, balanced_orders, host, output, record, summarize
from containers import RUSTFLAGS

# Destination length, source length, requested words, calls in each timed sample.
CASES = {
    "zero": (0, 0, 0, 262144), "one": (1, 1, 1, 131072), "small-15": (15, 15, 15, 65536),
    "small-32": (32, 32, 32, 32768), "full-4096": (4096, 4096, 4096, 256),
    "full-131072": (131072, 131072, 131072, 16), "src-late": (4096, 4095, 4096, 256),
    "dst-late": (4095, 4096, 4096, 256), "both-late": (4095, 4095, 4096, 256),
    "max-request": (17, 16, MASK, 65536),
}


def shape(root):
    exe = root / "run"
    symbols = output("nm", "-S", "--defined-only", exe)
    sizes = {name: int(n, 16) for n, name in re.findall(r"^[0-9a-f]+ ([0-9a-f]+) [Tt] (vive_transform_frame|transform|procedure_\d+)$", symbols, re.M)}
    asm = "\n".join(output("objdump", "-drw", "-Mintel", f"--disassemble={name}", exe) for name in sizes)
    (root / "transform.asm").write_text(asm)
    return dict(symbol_bytes=sizes, packed_adds=len(re.findall(r"\bvpaddq\b", asm)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for side in ("baseline", "candidate"):
        cli.add_argument("--" + side, type=Path, required=True)
        cli.add_argument("--" + side + "-runtime", type=Path, required=True)
        cli.add_argument("--" + side + "-revision", required=True)
    cli.add_argument("--cpu", type=int, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--records", type=Path)
    cli.add_argument("--cycles", type=int, default=6)
    cli.add_argument("--workload", choices=["transform", "frame"], default="transform")
    cli.add_argument("--comparison", choices=["lt", "eq"], default="lt")
    opts = cli.parse_args()
    out = opts.out.resolve()
    methods = {"baseline": (opts.baseline, opts.baseline_runtime), "candidate": (opts.candidate, opts.candidate_runtime),
               "rust": (None, opts.candidate_runtime), "cpp": (None, opts.candidate_runtime)}
    checked, shapes = {}, {}
    frame = opts.workload == "frame"
    source = HERE / ("owned-prefix.vive" if frame else "transform.vive")
    if opts.comparison == "eq":
        out.mkdir(parents=True, exist_ok=True)
        variant = out / source.name
        variant.write_text(with_header(source.read_text(), EQUALITY))
        source = variant
    build_method, check_method = (build_frame, verify_frame) if frame else (build, verify_all)
    cases = {k: (d, s, n, max(4, calls // 4) if frame else calls) for k, (d,s,n,calls) in CASES.items()}
    for name, (compiler, runtime) in methods.items():
        lib = build_method(out / name, name, compiler, runtime, source)
        checked[name] = check_method(lib)
        shapes[name] = shape(out / name)
    os.sched_setaffinity(0, {opts.cpu})
    orders = balanced_orders(list(methods))
    rows, rng = [], random.Random(54281)
    for cycle in range(opts.cycles):
        rng.shuffle(orders)
        for k, order in enumerate(orders):
            trial = cycle * len(orders) + k
            seed = rng.getrandbits(64)
            for case in rng.sample(list(cases), len(cases)):
                d, s, n, calls = cases[case]
                for pos, name in enumerate(order):
                    ns = int(output(out / name / "run", *map(str, (d, s, n, calls, seed))))
                    rows.append(dict(case=case, trial=trial, position=pos, method=name, seed=seed, calls=calls, elapsed_ns=ns))
    report = host(opts.cpu)
    scope = ("Complete copied-buffer export, including three allocations, copies, transform, digest and release. "
             "Rust and C++ use their transform through the same C allocation and digest adapter." if frame else __doc__)
    report.update(scope=scope, comparison=opts.comparison, baseline_revision=opts.baseline_revision, candidate_revision=opts.candidate_revision,
                  native_cc=output(CC, "--version").splitlines()[0],
                  cflags=[*CFLAGS, "-fPIC", "-std=c11"], cppflags=[*CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti"],
                  rustflags=[*RUSTFLAGS, "-Crelocation-model=pic"], link_flags=["-Wl,--gc-sections", "-pthread", "-lm", "-ldl"],
                  cases=cases, untimed_cases=checked, codegen=shapes, cycles=opts.cycles,
                  summary=summarize(cases, methods, rows, "candidate"), timings=rows)
    stem = opts.workload + ("-eq" if opts.comparison == "eq" else "") + "-linux"
    record(out, opts.records, stem, report)


if __name__ == "__main__":
    main()
