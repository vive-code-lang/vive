"""Compare Rust Number::as_f64 with the checked Vive scalar region and emitted native code."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import cases

CORE = HERE.parents[3] / "core"
REGION = CORE / "design/ieee"
SOURCE = REGION / "consumers/number.vive"
NAMES = ["number_positive", "number_negative", "number_float"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--core-lib", type=Path, default=CORE / ".lake/build/lib/lean")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lean, core_lib = args.lean.resolve(), args.core_lib.resolve()
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]),
               LEAN_PATH=os.pathsep.join(map(str, (work / "lean", core_lib))))
    checked = subprocess.check_output([sys.executable, REGION / "build_regions.py", "--lean", lean,
                                       "--core-lib", core_lib, "--work", work / "lean", "check", SOURCE], text=True)
    # The experimental emitter follows declaration order when naming its exports.
    assert checked.splitlines() == NAMES, checked
    region_cli = [lean, "--run", "Region.lean"]
    with (work / "projection.c").open("wb") as out:
        subprocess.run([*region_cli, "emit", SOURCE], cwd=REGION, env=env, stdout=out, check=True)
    subprocess.run([args.cc, "-std=c11", "-O2", "-frounding-math", "-ffp-contract=off", "-fno-fast-math",
                    "-I", REGION, "-c", work / "projection.c", "-o", work / "projection.o"], check=True)
    subprocess.run(["ar", "rcs", work / "libprojection.a", work / "projection.o"], check=True)
    target = work / "target"
    subprocess.run(["cargo", "rustc", "--locked", "--manifest-path", HERE / "Cargo.toml", "--target-dir", target,
                    "--bin", "number-oracle", "--", "-L", f"native={work}", "-l", "static=projection"], check=True)

    inputs = work / "inputs.txt"
    inputs.write_text("".join(f"{kind} {value}\n" for kind, value in cases()))
    with inputs.open("rb") as src, (work / "rust.tsv").open("wb") as out:
        subprocess.run([target / "debug/number-oracle"], stdin=src, stdout=out, check=True)
    joined = [line.split() for line in (work / "rust.tsv").read_text().splitlines()]
    calls = work / "calls.txt"
    calls.write_text("".join(f"{entry} {payload}\n" for _, _, entry, payload, _, _ in joined))
    with calls.open("rb") as src, (work / "reference.tsv").open("wb") as out:
        subprocess.run([*region_cli, "run", SOURCE], cwd=REGION, env=env, stdin=src, stdout=out, check=True)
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
