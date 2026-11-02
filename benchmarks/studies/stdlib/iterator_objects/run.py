"""Recompile the original iterator and guarded document-window translation units."""
from pathlib import Path
import argparse
import json
import os
import platform
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
HEADER_REV = "ff8eae2e19f0d241b9c1a246dcd48d0551b2f199"


def header(name, directory):
    history = Path(os.getenv("VIVE_BENCH_HISTORY_DIR", ROOT))
    path = "core/runtime/" + name
    staged = history / HEADER_REV / path
    data = staged.read_bytes() if staged.is_file() else subprocess.check_output(
        ["git", "-C", history, "show", HEADER_REV + ":" + path])
    (directory / name).write_bytes(data)
    for dependency in re.findall(rb'^#include "([^"]+)"', data, re.M):
        child = dependency.decode()
        if not (directory / child).exists(): header(child, directory)


def run(args, tmp):
    header("values.h", tmp)
    flags = ["-std=c11", "-O3", "-march=x86-64-v3", "-I", tmp]
    rows = []
    if args.family == "vector-back":
        source = ROOT / "core/bench/vector-iteration/results/back-only/sources"
        for name in ("public", "raw", "direct"):
            obj = tmp / (name + ".o")
            subprocess.run([args.cc, *flags, "-c", source / (name + ".c"), "-o", obj], check=True)
            section = tmp / (name + ".text")
            subprocess.run([args.objcopy, "--dump-section", ".text=" + str(section), obj], check=True)
            original = (source / (name + ".text")).read_bytes()
            actual = section.read_bytes()
            if actual != original:
                raise RuntimeError(f"{name}: {len(actual)} bytes differ from the original {len(original)}-byte section")
            rows.append(dict(source=name + ".c", section=".text", bytes=len(actual), archived_bytes_equal=True))
        public = (tmp / "public.text").read_bytes()
        assert all((tmp / (s + ".text")).read_bytes() == public for s in ("raw", "direct"))
    else:
        header("host_owned_storage.h", tmp)
        expected = json.loads((HERE / "deque/extents.json").read_text())
        for name, original in expected.items():
            obj = tmp / (name + ".o")
            subprocess.run([args.cc, *flags, "-fPIC", "-c", HERE / "deque" / (name + ".c"), "-o", obj], check=True)
            symbols = subprocess.check_output([args.nm, "--format=posix", "--defined-only",
                                              "--print-size", "--radix=d", obj], text=True)
            actual = {t[0]: dict(symbol=t[0], kind=t[1], offset=int(t[2]), size=int(t[3]))
                      for line in symbols.splitlines() if len(t := line.split()) == 4 and t[1] in ("t", "T")}
            if list(sorted(actual.values(), key=lambda r: r["symbol"])) != sorted(original, key=lambda r: r["symbol"]):
                raise RuntimeError(f"{name}: different function extents\n{symbols}")
            rows.extend(dict(object=name + ".o", **r) for r in original)
    return dict(family=args.family, runtime_header_source=HEADER_REV, compiler=subprocess.check_output(
        [args.cc, "--version"], text=True).splitlines()[0], arch=platform.machine(), observations=rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("family", choices=("vector-back", "deque-window"))
    cli.add_argument("--cc", default=os.getenv("CC", "clang"))
    cli.add_argument("--nm", default="nm")
    cli.add_argument("--objcopy", default="objcopy")
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-iterator-objects-") as folder:
        result = run(args, Path(folder))
    body = json.dumps(result, indent=2) + "\n"
    if args.output: args.output.write_text(body)
    else: print(body, end="")


if __name__ == "__main__":
    main()
