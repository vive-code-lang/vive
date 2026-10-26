"""Compare complete calls on two already-owned buffers, including partial failures."""
import argparse
import os
from pathlib import Path
import random
import re

from check import HERE, MASK, build, verify_all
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
    sizes = {name: int(n, 16) for n, name in re.findall(r"^[0-9a-f]+ ([0-9a-f]+) [Tt] (transform|procedure_1)\b", symbols, re.M)}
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
    opts = cli.parse_args()
    out = opts.out.resolve()
    methods = {"baseline": (opts.baseline, opts.baseline_runtime), "candidate": (opts.candidate, opts.candidate_runtime),
               "rust": (None, opts.candidate_runtime), "cpp": (None, opts.candidate_runtime)}
    checked, shapes = {}, {}
    for name, (compiler, runtime) in methods.items():
        lib = build(out / name, name, compiler, runtime)
        checked[name] = verify_all(lib)
        shapes[name] = shape(out / name)
    os.sched_setaffinity(0, {opts.cpu})
    orders = balanced_orders(list(methods))
    rows, rng = [], random.Random(54281)
    for cycle in range(opts.cycles):
        rng.shuffle(orders)
        for k, order in enumerate(orders):
            trial = cycle * len(orders) + k
            seed = rng.getrandbits(64)
            for case in rng.sample(list(CASES), len(CASES)):
                d, s, n, calls = CASES[case]
                for pos, name in enumerate(order):
                    ns = int(output(out / name / "run", *map(str, (d, s, n, calls, seed))))
                    rows.append(dict(case=case, trial=trial, position=pos, method=name, seed=seed, calls=calls, elapsed_ns=ns))
    report = host(opts.cpu)
    report.update(scope=__doc__, baseline_revision=opts.baseline_revision, candidate_revision=opts.candidate_revision,
                  cflags=[*CFLAGS, "-fPIC", "-std=c11"], cppflags=[*CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti"],
                  rustflags=[*RUSTFLAGS, "-Crelocation-model=pic"], link_flags=["-Wl,--gc-sections", "-pthread", "-lm", "-ldl"],
                  cases=CASES, untimed_cases=checked, codegen=shapes, cycles=opts.cycles,
                  summary=summarize(CASES, methods, rows, "candidate"), timings=rows)
    record(out, opts.records, "transform-linux", report)


if __name__ == "__main__":
    main()
