"""Measure the eight original Apple object and source extents for each transpose worker."""
import argparse
import fcntl
import json
from pathlib import Path
import platform
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import BASE, CORE, COMPILER, ROOT, TRANSPOSE, export, extract
from benchmarks.build import build_compiler

RECORD = "7caa2bb5b22d988091ae6a1234f7f43556baf35a"
RECEIPT = TRANSPOSE + "experiments/dispatch/macos-arm64/provenance.json"
WORKERS = {"baseline": (BASE, TRANSPOSE + "transpose.vive"),
           "packed": (RECORD, TRANSPOSE + "experiments/dispatch/packed.vive"),
           "rows": (RECORD, TRANSPOSE + "experiments/dispatch/rows.vive")}


def original(repo, revision, path):
    return subprocess.check_output(["git", "-C", repo, "show", revision + ":" + path])


def issue(args):
    output = args.cache.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with (output / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        receipt = output / "build.json"
        if receipt.is_file():
            return output, json.loads(receipt.read_text())
        core = args.issuer.resolve() if args.issuer else output / "source/core"
        if not args.issuer:
            (output / "source").mkdir(exist_ok=True)
            extract(args.repo, CORE, COMPILER, output / "source")
        native = build_compiler(core, args.lake)
        commands = {}
        for name, (revision, path) in WORKERS.items():
            source, unit, obj = (output / (name + ext) for ext in (".vive", ".c", ".o"))
            source.write_bytes(original(args.repo, revision, path))
            exported = export(native, source, "transpose_slice", "vive_transpose_slice", unit)
            compiled = [args.cc, "-std=c11", "-O3", "-fPIC", "-I", str(core / "runtime"), "-c", str(unit), "-o", str(obj)]
            subprocess.run(compiled, check=True)
            commands[name] = {"source_revision": revision, "path": path, "export": exported, "compile": compiled}
        meta = {"issuer": CORE, "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                "workers": commands}
        receipt.write_text(json.dumps(meta, indent=2) + "\n")
        return output, meta


def observe(directory, name):
    obj = directory / (name + ".o")
    symbols = subprocess.check_output(["nm", "-gU", obj], text=True).splitlines()
    if [s.split()[-1] for s in symbols] != ["_vive_transpose_slice"]:
        raise ValueError(f"unexpected public Mach-O definitions in {name}: {symbols}")
    raw = subprocess.check_output(["size", obj], text=True).splitlines()
    sections = dict(zip(raw[0].split(), raw[1].split(), strict=True))
    return {"mach_o_file": obj.stat().st_size, "text": int(sections["__TEXT"]),
            "data": int(sections["__DATA"]), "objc": int(sections["__OBJC"]),
            "other_sections": int(sections["others"]), "section_total": int(sections["dec"]),
            "vive_source": (directory / (name + ".vive")).stat().st_size,
            "c_source": (directory / (name + ".c")).stat().st_size}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/transpose-dispatch-footprints")
    p.add_argument("--issuer", type=Path, help="existing fc5d5d530 Core compiler and runtime")
    p.add_argument("--lake", default="lake")
    p.add_argument("--cc", default="cc")
    p.add_argument("--original-products", type=Path, help="regrade the nine surviving original source/C/object files")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        p.error("this receiver observes the original Darwin arm64 Mach-O object format")
    receipt = json.loads(original(args.repo, RECORD, RECEIPT))
    recorded = receipt["physical_object_sizes_bytes"]
    if args.original_products:
        products, build = args.original_products, {"issuer": CORE, "cc": receipt["ffmpeg"]["stock"][1]}
    else:
        products, build = issue(args)
    measured = {name: observe(products, name) for name in WORKERS}
    differences = {name: {k: {"recorded": n, "measured": measured[name][k]} for k, n in recorded[name].items()
                          if n != measured[name][k]} for name in WORKERS}
    if args.original_products and any(differences.values()):
        raise ValueError(f"original Mach-O extent mismatch: {differences}")
    result = {"source": "original retained products" if args.original_products else "fresh source issue",
              "original_record": RECORD + ":" + RECEIPT, "build": build, "original": recorded,
              "measured": measured, "differences": differences}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"source": result["source"], "workers": len(WORKERS), "observations": 24,
                      "different_extents": sum(map(len, differences.values()))}))


if __name__ == "__main__":
    main()
