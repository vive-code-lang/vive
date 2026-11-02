"""Issue the original specialized query families and measure their linked ELF extents."""
from pathlib import Path
import argparse
import csv
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock

SOURCE = "dd378c18479fd52708b38e85c52cf74d66d299f0"
FIELDS = ("targets", "target_bytes", "text_bytes", "table_bytes", "relocation_bytes", "stripped_dso_bytes")


def prepare(repo, cache):
    core = cache / SOURCE / "core"
    with issuer_lock(core.parent):
        if not (core / "std/structural_keys.vive").is_file():
            paths = ["core/Vive", "core/tools/emitters", "core/bench/kernels/shapes.py",
                     "core/bench/kernels/shapes.tsv", "core/lean-toolchain", "core/lakefile.toml",
                     "core/lake-manifest.json", "core/std/structural_keys.vive"]
            archive(repo, SOURCE, paths, core.parent)
    return core


def measurements(path):
    with path.open() as table:
        return [{**row, **{key: int(row[key]) for key in FIELDS}}
                for row in csv.DictReader(table, delimiter="\t")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/query-shape-products")
    parser.add_argument("--core", type=Path, help="prepared original Core and its bench/kernels operator")
    parser.add_argument("--out", type=Path, help="retain all C/C++/Rust units, objects, ELF files and measurements")
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--clangxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    core = args.core.resolve() if args.core else prepare(args.repo.resolve(), args.cache.resolve())
    with tempfile.TemporaryDirectory(prefix="vive-query-shapes-") as scratch:
        directory = Path(scratch)
        products = args.out.resolve() if args.out else directory / "products"
        products.mkdir(parents=True, exist_ok=True)
        tools = directory / "tools"
        tools.mkdir()
        for name, selected in (("clang", args.clang), ("clang++", args.clangxx), ("rustc", args.rustc)):
            (tools / name).symlink_to(shutil.which(selected) or selected)
        environment = {**os.environ, "PATH": str(tools) + os.pathsep + os.environ["PATH"],
                       "RUSTUP_TOOLCHAIN": "1.95.0"}
        subprocess.run([sys.executable, core / "bench/kernels/shapes.py", products],
                       env=environment, check=True, stdout=sys.stderr)
        original = measurements(core / "bench/kernels/shapes.tsv")
        fresh = measurements(products / "shapes.tsv")
        equal = {key: sum(old[key] == new[key] for old, new in zip(original, fresh, strict=True))
                 for key in FIELDS}
        for old, new in zip(original, fresh, strict=True):
            assert (old["query"], old["types"], old["icf"]) == (new["query"], new["types"], new["icf"])
            assert old["language"] == new["language"] or (old["language"] == "colang" and new["language"] == "vive")
        report = {"source": SOURCE, "original_elf_images": len(original),
                  "issued_elf_images": len(fresh), "extent_matches": equal, "observations": fresh,
                  "scope": "Two real query functions at 1, 8 and 32 layouts, three language products and both linker ICF modes. Every dispatch entry is called before the linked file is released."}
        if args.out:
            (products / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report))


if __name__ == "__main__":
    main()
