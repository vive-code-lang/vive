"""Measure a whole table of owned alternatives using one common native driver."""
import argparse
import csv
import functools
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
ARMS = ["core", "inline", "rust", "cpp"]
MASK = 2**64 - 1
commands = []


def run(args, **kwargs):
    args = [str(x) for x in args]
    commands.append(args)
    return subprocess.run(args, text=True, check=True, stdout=subprocess.PIPE, **kwargs).stdout


@functools.lru_cache(maxsize=None)
def oracle(n, seed, mode):
    values = []
    pairs = 0
    x = seed
    for i in range(n):
        x = (x * 6364136223846793005 + 1442695040888963407) & MASK
        paired = (0, i & 1, x >> 63)[mode]
        values.append((x + 3 * (x ^ i)) & MASK if paired else x)
        pairs += paired
    digest = 14695981039346656037
    for value in reversed(values):
        digest = ((digest ^ value) * 1099511628211) & MASK
    return digest, pairs


def build(core, out, a):
    bins = core / ".lake/build/bin"
    src = HERE / "table.vive"
    (out / "admission.txt").write_text(run([bins / "vive", "check", src]))
    (out / "public-table.c").write_text(run([bins / "nativeC", "export", src, "choice_table", "vive_public_table"]))
    proof = run([a.lean, "--run", HERE.parent / "Inline.lean", "Row", "One", "Two", out / "row.h"])
    (out / "proof.txt").write_text(proof)
    machine = ["-O3", "-march=x86-64", "-fno-lto"]
    for source, name in [(out / "public-table.c", "core"), (HERE / "inline.c", "inline")]:
        run([a.cc, "-std=c11", *machine, "-I", out, "-I", core / "runtime", "-c",
             source, "-o", out / f"{name}.o"])
    run([a.cxx, "-std=c++20", *machine, "-c", HERE / "control.cpp", "-o", out / "cpp.o"])
    run([a.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
         "-Ctarget-cpu=x86-64", "--emit", f"link={out/'rust.a'},obj={out/'rust.o'}", HERE / "control.rs"])
    run([a.cxx, "-std=c++20", *machine, "-c", HERE / "audit-new.cpp", "-o", out / "audit-new.o"])
    for name, flags, extra in [
        ("timed", [], []),
        ("audit", ["-DALLOCATION_AUDIT"], [out / "audit-new.o", "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]),
    ]:
        driver = out / f"{name}-driver.o"
        run([a.cc, "-std=c11", *machine, *flags, "-c", HERE / "driver.c", "-o", driver])
        run([a.cxx, driver, out / "core.o", out / "inline.o", out / "cpp.o", out / "rust.a", *extra,
             "-ldl", "-lm", "-pthread", "-o", out / name])
    (out / "sizes.txt").write_text(run(["size", *[out / (arm + ".o") for arm in ARMS]]))
    layout = run([out / "timed", "layout"]).strip()
    info = {"source": run(["git", "-C", core, "rev-parse", "HEAD"]).strip(),
            "rust_cpp_layout": list(map(int, layout.split())), "machine": platform.machine(),
            "cpu": sorted(os.sched_getaffinity(0)),
            "tools": {tool: run([tool, "--version"]).splitlines()[0] for tool in [a.cc, a.cxx, a.rustc, a.lean]}}
    (out / "build.json").write_text(json.dumps(info, indent=2) + "\n")


def tsv(path, header, rows):
    with path.open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def controls(core, out):
    seed = 0x9E3779B97F4A7C15
    cases = []
    for n, mode, arm in itertools.product([0, 1, 8, 32, 4096], range(3), range(4)):
        denials = [-1]
        if n in (1, 8):
            denials += sorted({0, 1, n // 2, n, n + 1})
        cases.extend((arm, n, seed, mode, 1, d) for d in denials)
    inputs = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    raw = run([out / "audit"], input=inputs)
    records = []
    for case, line in zip(cases, raw.splitlines(), strict=True):
        arm, n, seed, mode, _, deny = case
        digest, paired = oracle(n, seed, mode)
        normal_attempts = (n + 1 if arm == 0 else 1) if n else 0
        can_finish = not (0 <= deny < normal_attempts)
        ok, word, requests, acquired, frees, allocated = map(int, line.split())
        assert (ok, word) == (int(can_finish), digest if can_finish else 413), (case, line)
        assert requests == (normal_attempts if can_finish else deny + 1), (case, line)
        assert acquired == frees == (normal_attempts if can_finish else deny), (case, line)
        if can_finish:
            expected_bytes = 48*n + 8*(n + paired) if arm == 0 else 24*n
            assert allocated == expected_bytes, (case, line, expected_bytes)
        records.append([ARMS[arm], n, seed, mode, deny, *line.split()])
    for arm, line in enumerate(run([out / "audit"], input="".join(
            f"{arm} {MASK} {seed} 2 1 -1\n" for arm in range(4))).splitlines()):
        assert list(map(int, line.split())) == [0, 413, 0, 0, 0, 0], (arm, line)
        records.append([ARMS[arm], MASK, seed, 2, -1, *line.split()])
    tsv(out / "allocations.tsv", ["arm", "n", "seed", "mode", "deny", "ok", "digest", "requests",
                                   "acquired", "freed", "requested_bytes"], records)
    reference = []
    for n, mode in itertools.product([0, 1, 8], range(3)):
        for deny in ([-1, 0, n] if n else [-1, 0]):
            args = [core / ".lake/build/bin/vive", "run", HERE / "table.vive", "choice_table",
                    n, seed, mode, "--fuel", 100000]
            if deny >= 0:
                args.extend(["--deny-allocation", deny])
            result = json.loads(run(args))
            ok = not n or deny < 0
            assert result == {"status": "ok" if ok else "err", "result": oracle(n, seed, mode)[0] if ok else None}
            reference.append([n, seed, mode, deny, result["status"], result["result"]])
    tsv(out / "reference.tsv", ["n", "seed", "mode", "deny", "status", "result"], reference)
    return len(records), len(reference)


def measure(out, diagnostic=False):
    rng = random.Random(0x821988)
    arms = ["inline", "conditional", "eager", "rust"] if diagnostic else ARMS
    focus = "eager" if diagnostic else "inline"
    prefix = "scalar-" if diagnostic else ""
    shapes = ([(4096, 2), (65536, 0), (65536, 1), (65536, 2)] if diagnostic
              else list(itertools.product([32, 4096, 65536], range(3))))
    permutations = list(itertools.permutations(range(len(arms))))
    sequences = {p: rng.sample(permutations, len(permutations)) for p in shapes}
    cases, commands_in = [], []
    for block in range(len(permutations)):
        for n, mode in rng.sample(shapes, len(shapes)):
            seed = (0x9E3779B97F4A7C15 + block * 0xD1B54A32D192ED03) & MASK
            reps = 262144 // n
            for pos, arm in enumerate(sequences[n, mode][block]):
                cases.append((block, n, mode, seed, pos, arms[arm], reps))
                commands_in.append(f"{arm} {n} {seed} {mode} {reps} -1\n")
    raw = run([out / (prefix + "timed")], input="".join(commands_in))
    by_shape = {shape: {} for shape in shapes}
    rows = []
    for case, line in zip(cases, raw.splitlines(), strict=True):
        block, n, mode, seed, _, arm, reps = case
        digest, wall, cpu, start, stop = map(int, line.split())
        assert digest == oracle(n, seed, mode)[0], (case, line)
        by_shape[n, mode].setdefault(block, {})[arm] = wall / reps
        rows.append([*case, digest, wall, cpu, start, stop])
    tsv(out / (prefix + "timing.tsv"), ["block","n","mode","seed","position","arm","repeats","digest","wall_ns",
                             "thread_ns","cpu_start","cpu_end"], rows)
    summary = []
    for (n, mode), blocks in by_shape.items():
        cells = list(blocks.values())
        med = {a: statistics.median(c[a] for c in cells) for a in arms}
        for baseline in (a for a in arms if a != focus):
            ratios = [c[focus] / c[baseline] for c in cells]
            q1, _, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            summary.append([n, mode, baseline, med[focus], med[baseline], statistics.median(ratios),
                            q1, q3, sum(x < 1 for x in ratios)])
    tsv(out / (prefix + "paired.tsv"), ["n","mode","baseline",focus+"_ns","baseline_ns","paired_ratio","q1","q3","wins"], summary)
    return len(rows)


def scalar_diagnostic(out, a):
    machine = ["-std=c11", "-O3", "-march=x86-64", "-fno-lto"]
    for name, flags in [("conditional", []), ("eager", ["-DEAGER"])]:
        run([a.cc, *machine, *flags, "-c", HERE / "flat.c", "-o", out / (name + ".o")])
    driver = out / "scalar-driver.o"
    run([a.cc, *machine, "-DFLAT_CONTROL", "-c", HERE / "driver.c", "-o", driver])
    run([a.cxx, driver, *[out / (n + ".o") for n in ["inline","conditional","eager","cpp"]],
         out / "rust.a", "-ldl", "-lm", "-pthread", "-o", out / "scalar-timed"])
    return measure(out, diagnostic=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("core", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--stage", choices=["all", "check", "measure", "scalar"], default="all")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--lean", default="lean")
    a = p.parse_args()
    core, out = a.core.resolve(), a.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if a.stage in ("all", "check"):
        build(core, out, a)
        print("native allocation cases, reference cases:", *controls(core, out))
    if a.stage in ("all", "measure"):
        print("timed calls grouped in balanced samples:", measure(out))
    if a.stage in ("all", "scalar"):
        print("scalar storage control samples:", scalar_diagnostic(out, a))
    (out / f"{a.stage}-commands.json").write_text(json.dumps(commands, indent=2) + "\n")


if __name__ == "__main__":
    main()

