"""Record one complete corpus traversal from the actual benchmark driver."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


# These are the complete populations in the 2111e6828 WavPack and DocID drivers.
CASES = {
    "wavpack-sign": ("wavpack", "flags16", 76, "trace_wavpack"),
    "defradb-docid-early": ("key_compare", "early", 128, "trace_key"),
    "defradb-docid-equal": ("key_compare", "equal", 128, "trace_key"),
    "defradb-docid-late": ("key_compare", "late", 128, "trace_key"),
}


def observe(product, shape, size, symbol, seed, observer, path):
    baseline = product["arms"]["cpp"]
    driver = product["driver"]
    direct = [driver, shape, baseline["library"], baseline["symbol"], "1", str(seed)]
    one_call = subprocess.check_output(direct, cwd=product["inputs"], text=True)
    counter = path.with_suffix(".count")
    env = {
        **os.environ,
        "TRACE_LIB": baseline["library"],
        "TRACE_SYMBOL": baseline["symbol"],
        "TRACE_OUT": str(path),
        "TRACE_COUNT": str(counter),
        "TRACE_SKIP": str((1 << 64) - 1),
    }
    args = [driver, shape, observer, symbol]
    subprocess.run([*args, "0", str(seed)], env=env, cwd=product["inputs"], stdout=subprocess.DEVNULL, check=True)
    validation_calls = int(counter.read_text())
    env["TRACE_SKIP"] = str(validation_calls + min(size, 64))
    full = subprocess.check_output([*args, str(size), str(seed)], env=env, cwd=product["inputs"], text=True)
    lines = path.read_text().splitlines()
    if len(lines) != size:
        raise ValueError(f"{path}: expected {size} observed calls, got {len(lines)}")
    counter.unlink()
    return {
        "validation_calls": validation_calls,
        "corpus_size": size,
        "one_call_witness": int(one_call.split()[1]),
        "one_corpus_witness": int(full.split()[1]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("built", type=Path, help="the directory produced by bench check")
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--seeds", nargs="+", type=int, default=[20261102, 7112026])
    args = parser.parse_args()
    products = json.loads((args.built / "build.json").read_text())["products"]
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    observer = out / ("trace.dylib" if sys.platform == "darwin" else "trace.so")
    link = [] if sys.platform == "darwin" else ["-ldl"]
    subprocess.run([args.cc, "-O2", "-fPIC", "-shared", Path(__file__).with_name("trace.c"), "-o", observer, *link], check=True)
    observations = {}
    for name, (kernel, shape, size, symbol) in CASES.items():
        observations[name] = {
            seed: observe(products[kernel], shape, size, symbol, seed, observer, out / f"{name}-{seed}.tsv")
            for seed in args.seeds
        }
    (out / "observations.json").write_text(json.dumps(observations, indent=2) + "\n")


if __name__ == "__main__":
    main()
