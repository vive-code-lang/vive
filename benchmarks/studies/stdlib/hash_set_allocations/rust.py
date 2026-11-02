#!/usr/bin/env python3
"""Measure the Rust HashSet allocator on the original set lifecycle inputs."""
import argparse
import fcntl
import gzip
import json
import os
import shutil
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROLES = {"insert": "rust_set_inserts", "extend": "rust_set_series"}


def prepare(args, version):
    build = args.cache / version.split()[1]
    build.mkdir(parents=True, exist_ok=True)
    with (build / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stamp = build / "rustc"
        if stamp.is_file() and stamp.read_text() == version:
            return build
        lib = build / "libset.a"
        controls = build / "hash_controls.rs"
        shutil.copyfile(HERE.parent / "xatu_collections/hash_controls.rs", controls)
        shutil.copyfile(HERE.parents[3] / "core/bench/packed-lookup/controls.rs", build / "packed_controls.rs")
        subprocess.run([args.rustc, HERE / "operators/rust.rs", "--crate-type", "staticlib", "--edition", "2021",
                        "-C", "opt-level=3", "-C", "panic=abort", "-o", lib], check=True,
                       env=os.environ | {"VIVE_SET_CONTROLS": str(controls.resolve())})
        for role, entry in ROLES.items():
            subprocess.run([args.cc, "-O3", "-Dvive_empty_map_region=" + entry, HERE / "operators/rust_count_driver.c",
                            lib, "-Wl,--gc-sections", "-ldl", "-lm", "-pthread", "-o", build / role], check=True)
        stamp.write_text(version)
    return build


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="run all 196 original input tuples for each Rust insertion mode")
    p.add_argument("--cache", type=Path, default=Path(os.getenv("VIVE_HASH_SET_RUST_CACHE", "/tmp/vive-set-rust-allocations")))
    p.add_argument("--rustc", default=os.getenv("RUSTC", "rustc"))
    p.add_argument("--cc", default=os.getenv("CC", "clang"))
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    version = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    build = prepare(args, version)
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        original = json.load(stream)
    examples = {(0, 5, 0), (7, 5, 0), (64, 5, 17)}
    selected = [i for i, inp in enumerate(original["inputs"]) if args.full or tuple(inp[:3]) in examples]
    wire = "".join(" ".join(map(str, original["inputs"][i])) + "\n" for i in selected)
    rows = []
    for role in ROLES:
        output = subprocess.check_output([build / role], input=wire, text=True)
        for i, line in zip(selected, output.splitlines(), strict=True):
            ok, digest, calls, size, releases = map(int, line.split())
            if [ok, digest] != original["outputs"]["stock"][i][:2]:
                raise ValueError((role, original["inputs"][i], line))
            n, salt, reserve, _ = original["inputs"][i]
            rows.append(dict(role=role, entries=n, salt=salt, reserve=reserve, ok=ok, digest=digest,
                             allocations=calls, requested_bytes=size, releases=releases))
    report = {"rustc": version, "inputs_per_role": len(selected), "original_result_matches": len(rows), "rows": rows}
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
