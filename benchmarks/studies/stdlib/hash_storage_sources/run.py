"""Measure the original hash lifecycle, storage phase and policy programs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FAMILIES = {
    "set": ("set-lifetime",),
    "map": ("map-first-capacity", "map-first-capacity-warm", "map-direct-reserve", "map-fast-insertion"),
    "phases": ("map-phases",),
    "delivery": ("dedicated-policies", "shared-policies", "opt-in-policies", "fewer-probes", "joined-policies"),
    "e2": ("public-e2",),
}


def measure(options, cell, program):
    arguments = [str(program), *cell["argv"]]
    raw = options.raw / (cell["provider"].replace("/", "-") + "-" + str(cell["original_pid"]) + ".callgrind")
    profile = cell["profile"]
    if not options.check_only:
        flags = ["--instr-atstart=no"] if profile == "policy" else ["--collect-atstart=no"]
        if profile in ("cold-series", "warm-series"):
            symbol = "vive_map_series" if profile == "cold-series" else "xatu_series_measured"
            flags.append("--toggle-collect=" + symbol)
        arguments = [options.valgrind, "--tool=callgrind", "--quiet", *flags,
                     "--callgrind-out-file=" + str(raw), *arguments]
    env = os.environ.copy()
    if profile != "policy":
        env["LD_BIND_NOW"] = "1"
    received = subprocess.run(arguments, input=cell["stdin"], text=True, capture_output=True, env=env, check=True)
    if received.stdout != cell["stdout"]:
        raise ValueError(f"{cell['provider']} {cell['argv']} returned {received.stdout!r}, expected {cell['stdout']!r}")
    result = {key: cell[key] for key in ("group", "arm", "operation", "provider", "argv", "stdin", "original_pid")}
    result["stdout"] = received.stdout
    if not options.check_only:
        total = int(re.search(r"^totals:\s+(\d+)", raw.read_text(), re.M)[1])
        result.update(Ir=total, original_Ir=cell["Ir"], original_normalizer=cell["normalizer"],
                      instructions_per_operation=total / cell["normalizer"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=FAMILIES)
    parser.add_argument("--full", action="store_true", help="measure every original case and treatment")
    parser.add_argument("--edition", choices=("original", "before", "after"), default="original")
    parser.add_argument("--products", type=Path, help="prepared provider-to-executable JSON")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_STORAGE_CACHE", "/tmp/vive-hash-storage-sources")))
    parser.add_argument("--issuers", type=Path, help="prepared nativeC and runtime roots, by original Git revision")
    parser.add_argument("--repo", type=Path, default=HERE.parents[3])
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=shutil.which("clang++-18") or "clang++")
    historical_rust = Path.home() / ".rustup/toolchains/1.88.0-x86_64-unknown-linux-gnu/bin/rustc"
    parser.add_argument("--rustc", default=os.getenv("RUSTC") or str(historical_rust if historical_rust.is_file() else "rustc"))
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--raw", type=Path, help="keep individual Callgrind files here")
    parser.add_argument("--check-only", action="store_true")
    options = parser.parse_args()
    observations = json.load(gzip.open(HERE / "original.json.gz"))
    selected = [row for row in observations if row["group"] in FAMILIES[options.family] and (options.full or row["quick"])]
    options.raw = options.raw or options.cache / "measurements" / options.family / options.edition
    options.raw.mkdir(parents=True, exist_ok=True)
    if options.products:
        products = json.loads(options.products.read_text())
    else:
        sys.path.insert(0, str(HERE))
        from products import build
        products = build(options, {row["provider"] for row in selected})
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        results = list(pool.map(lambda row: measure(options, row, products[row["provider"]]), selected))
    report = {"family": options.family, "edition": options.edition, "full": options.full,
              "complete_output_matches": len(results), "rows": results}
    if not options.check_only:
        report["original_Ir_matches"] = sum(row["Ir"] == row["original_Ir"] for row in results)
    encoded = json.dumps(report, indent=2) + "\n"
    if options.out:
        options.out.parent.mkdir(parents=True, exist_ok=True)
        options.out.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
