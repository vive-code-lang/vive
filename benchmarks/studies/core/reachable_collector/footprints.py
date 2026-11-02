"""Measure the issued Lean C and ELF object for the two original Instantiation modules."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from instructions import ROOT, TRIAL, source_tools


def observe(directory, size):
    generated = directory / "Instantiation.c"
    obj = directory / "Instantiation.c.o.export"
    with obj.open("rb") as stream:
        if stream.read(4) != b"\x7fELF":
            raise ValueError("The original module size profile requires a Linux ELF object")
    sections = [line.split() for line in subprocess.check_output([size, "-A", obj], text=True).splitlines()]
    text_bytes = sum(int(fields[1]) for fields in sections
                     if fields and (fields[0] == ".text" or fields[0].startswith(".text.")))
    aggregate = int(subprocess.check_output([size, obj], text=True).splitlines()[1].split()[0])
    return {"generated_c_bytes": generated.stat().st_size, "object_bytes": obj.stat().st_size,
            "size_text_bytes": aggregate, "elf_text_sections_bytes": text_bytes}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks" / TRIAL["id"])
    p.add_argument("--lake")
    p.add_argument("--threads", type=int)
    p.add_argument("--size", default="size")
    p.add_argument("--stock-directory", type=Path, help="directory containing the actual issued C and .c.o.export")
    p.add_argument("--candidate-directory", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.stock_directory or args.candidate_directory:
        if not args.stock_directory or not args.candidate_directory:
            p.error("supply both measured module directories")
        roots = {"baseline": args.stock_directory, "selected": args.candidate_directory}
    else:
        products = source_tools(args, args.cache.resolve(), ["linear"])
        roots = {name: exe.parents[3] / ".lake/build/ir/Vive/Values" for name, exe in products.items()}
    rows = {arm: observe(path, args.size) for arm, path in roots.items()}
    result = {"study": "core-reachable-collector-footprints", "stock": TRIAL["stock"], "candidate": TRIAL["candidate"],
              "rows": rows, "delta_bytes": {k: rows["selected"][k] - v for k, v in rows["baseline"].items()}}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
        print(json.dumps({"output": str(args.output), "delta_bytes": result["delta_bytes"]}))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
