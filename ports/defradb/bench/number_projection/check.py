"""Compare Rust Number::as_f64 with the ordinary Vive machine and native exports."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess

from fixtures import cases

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
NAMES = ["number_positive", "number_negative", "number_float"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=CORE, help="Built Core source tree")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lean, core = args.lean.resolve(), args.core.resolve()
    source = core / "design/ieee/consumers/number.vive"
    generated = work / "generated"
    symbols = [(name, f"vive_{name}") for name in NAMES]
    subprocess.run([core / ".lake/build/bin/nativeC", "export-many", source, generated,
                    *(arg for pair in symbols for arg in pair)], check=True)
    objects = []
    for unit in [*(generated / f"{symbol}.c" for _, symbol in symbols), HERE / "rounding.c"]:
        obj = work / (unit.stem + ".o")
        subprocess.run([args.cc, "-std=c11", "-O2", "-frounding-math", "-ffp-contract=off", "-fno-fast-math",
                        "-I", core / "runtime", "-c", unit, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", work / "libprojection.a", *objects], check=True)
    target = work / "target"
    subprocess.run(["cargo", "rustc", "--locked", "--manifest-path", HERE / "Cargo.toml", "--target-dir", target,
                    "--bin", "number-oracle", "--", "-L", f"native={work}", "-l", "static=projection"],
                   cwd=work, check=True)

    oracle = target / "debug/number-oracle"
    with (work / "rounding.tsv").open("wb") as out:
        subprocess.run([oracle, "--upward"], stdout=out, check=True)
    inputs = work / "inputs.txt"
    inputs.write_text("".join(f"{kind} {value}\n" for kind, value in cases()))
    with inputs.open("rb") as src, (work / "rust.tsv").open("wb") as out:
        subprocess.run([oracle], stdin=src, stdout=out, check=True)
    joined = [line.split() for line in (work / "rust.tsv").read_text().splitlines()]
    calls = work / "calls.txt"
    calls.write_text("".join(f"{entry} {payload}\n" for _, _, entry, payload, _, _ in joined))
    with calls.open("rb") as src, (work / "reference.tsv").open("wb") as out:
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]), LEAN_PATH=str(core / ".lake/build/lib/lean"))
        subprocess.run([lean, "--run", core / "design/ieee/MachineProbe.lean", source],
                       env=env, stdin=src, stdout=out, check=True)
    counts = Counter()
    for (kind, raw), row, ref in zip(cases(), joined, (work / "reference.tsv").read_text().splitlines(), strict=True):
        factory, word, entry, payload, expected, actual = row
        assert (factory, int(word), int(payload)) == (kind, raw, raw), row
        assert entry == ("number_float" if kind == "f" else
                         "number_negative" if kind == "i" and raw >> 63 else "number_positive"), row
        assert expected == actual == ref, (row, ref)
        counts[entry] += 1
    print(json.dumps({"cases": len(joined), "by_entry": dict(counts)}))


if __name__ == "__main__":
    main()
