"""Observe allocation attempts, requested bytes and releases in the original short-set histories."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.hash_storage_sources import products


def prepare(options, role):
    name = "set-lifetime/" + role
    spec = products.source()["programs"][name]
    ordinary = products.compile_one(options, name, spec).parent
    directory = options.cache / "set-allocation" / options.edition / role
    host = HERE / "operators"
    config = json.dumps([spec, str(ordinary), options.cc, options.cxx], sort_keys=True)
    with products.locked(directory):
        program = directory / "count"
        stamp = directory / "options.json"
        if program.exists() and stamp.exists() and stamp.read_text() == config:
            return program
        cc = [options.cc, *products.FLAGS, "-std=c11"]
        caller = directory / "caller.o"
        subprocess.run([*cc, "-Dvive_empty_map_region=vive_set_series", "-c", host / "driver.c", "-o", caller], check=True)
        if role == "stock":
            allocator = directory / "new.o"
            subprocess.run([options.cxx, *products.FLAGS, "-std=c++20", "-c", host / "new.cc", "-o", allocator], check=True)
            command = [options.cxx, caller, ordinary / "implementation.o", allocator]
        else:
            pin = {"before": products.BEFORE, "after": products.AFTER}.get(options.edition, spec["issuer"])
            core = products.issuer(options, pin)
            obj = directory / "counted.o"
            subprocess.run([*cc, "-I", core / "runtime", "-include", host / "alloc.h", "-c", ordinary / "issued.c", "-o", obj], check=True)
            command = [options.cc, caller, obj]
            if options.edition != "original":
                command += [*products.FLAGS, "-I", core / "runtime", core / "runtime/runtime.c"]
        subprocess.run([*command, "-o", program], check=True)
        stamp.write_text(config)
    return program


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="run all 196 original histories per provider")
    p.add_argument("--edition", choices=("original", "before", "after"), default="original")
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_HASH_STORAGE_CACHE", "/tmp/vive-hash-storage-sources")))
    p.add_argument("--issuers", type=Path, help="prepared nativeC and runtime roots")
    p.add_argument("--products", type=Path, help="map of the three previously prepared allocation executables")
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cc", default=shutil.which("clang-18") or "clang")
    p.add_argument("--cxx", default=shutil.which("clang++-18") or "clang++")
    p.add_argument("--lake", default="lake")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    args.rustc = os.getenv("RUSTC", "rustc")
    original = json.load(gzip.open(HERE / "original.json.gz"))
    indices = [i for i, cell in enumerate(original["inputs"]) if args.full or tuple(cell[:3]) in
               {(0, 5, 0), (3, 5, 0), (64, 18446744073709551612, 64)}]
    wire = "".join(" ".join(map(str, original["inputs"][i])) + "\n" for i in indices)
    available = json.loads(args.products.read_text()) if args.products else {}
    rows = []
    for role, baseline in original["outputs"].items():
        exe = available[role] if args.products else prepare(args, role)
        output = subprocess.check_output([exe], input=wire, text=True, env=os.environ | {"LD_BIND_NOW": "1"})
        actual = [list(map(int, line.split())) for line in output.splitlines()]
        expected = [baseline[i] for i in indices]
        if actual != expected:
            raise ValueError(f"{role} allocation histories differ from their complete original result")
        for i, frame in zip(indices, actual, strict=True):
            n, salt, reserve, _ = original["inputs"][i]
            ok, digest, allocations, requested, releases = frame
            rows.append(dict(role=role, entries=n, salt=salt, reserve=reserve, ok=ok, digest=digest,
                             allocations=allocations, requested_bytes=requested, releases=releases))
    text = json.dumps({"edition": args.edition, "inputs_per_role": len(indices), "complete_original_matches": len(rows), "rows": rows}, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
