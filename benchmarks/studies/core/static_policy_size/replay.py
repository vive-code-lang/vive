"""Rebuild scalar policy dispatch and measure its generated C, relocatable objects and stripped ELF libraries."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "footprints"))
from objects import ROOT, compiler

REVISIONS = {
    "historical": "8cb65a788aa7578ab5f64380bd519999200d35c7",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
TABLE_KEYS = {
    "measurements": ("nominal_fallbacks", "call", "cc", "level"),
    "external": ("nominal_fallbacks", "language", "level"),
    "chain": ("nominal", "gcc_level"),
}


def table(path):
    with path.open() as source:
        return list(csv.DictReader(source, delimiter="\t"))


def original_matches(name, fresh):
    keys = TABLE_KEYS[name]
    original = {tuple(row[k] for k in keys): row for row in table(HERE / "original" / (name + ".tsv"))}
    differences = []
    matches = 0
    for row in fresh:
        key = tuple(row[k] for k in keys)
        changed = {field: [original[key][field], value] for field, value in row.items()
                   if value != original[key][field]}
        if changed:
            differences.append(dict(selection=dict(zip(keys, key)), fields=changed))
        else:
            matches += 1
    return dict(rows=len(fresh), exact_rows=matches, differences=differences)


def original_products(root, controls, sizes):
    names = {}
    for n in sizes:
        for mode in ("ordinary", "explicit"):
            names[f"{mode}-{n}.c"] = root
            for profile in (1, 2, 3, 4):
                for suffix in ("o", "so"):
                    names[f"{mode}-{n}-{profile}.{suffix}"] = root
        for language, opts in (("cpp-clang", ("O3", "Oz")), ("cpp-gcc", ("O3", "Os")),
                               ("rust", ("3", "z"))):
            for opt in opts:
                for suffix in ("o", "so"):
                    names[f"{language}-{n}-{opt}.{suffix}"] = controls
        for opt in ("O3", "Os"):
            names[f"chain-{n}-{opt}.o"] = root
    return names


def compare_products(left, names):
    result = []
    for name, folder in names.items():
        previous = (left / name).read_bytes()
        current = (folder / name).read_bytes()
        result.append(dict(file=name, original_bytes=len(previous), current_bytes=len(current),
                           identical=previous == current))
    return result


def produce(name, argv, sizes):
    subprocess.run([sys.executable, HERE / "producer" / (name + ".py"), *argv,
                    "--nominal", *map(str, sizes)], check=True, stdout=subprocess.PIPE)


def collect(args, directory):
    sizes = (1, 8, 32) if args.profile == "original" else (8,)
    controls = directory / "controls"
    produce("control_sizes", ["--out", controls, "--rustc", args.rustc], sizes)
    external = table(controls / "external.tsv")
    result = dict(profile=args.profile, nominal=list(sizes), external=external,
                  original_external=original_matches("external", external), issuers={},
                  external_native_calls=sum(int(row["histories"]) for row in external),
                  external_tools=(controls / "control-tools.txt").read_text())
    overrides = {name: path.resolve() for name in args.issuers
                 if (path := getattr(args, name + "_core")) is not None}
    for role in args.issuers:
        core, _ = compiler(role, REVISIONS, overrides, args.cache / "issuers", args.lake)
        output = directory / role
        parameters = ["--core", core, "--out", output, "--issuer-revision", REVISIONS[role]]
        if role == "after":
            parameters.append("--unified")
        produce("size_study", parameters, sizes)
        for n in sizes:
            (output / f"control-{n}.cc").write_bytes((controls / f"control-{n}.cc").read_bytes())
        produce("chain_sizes", ["--out", output], sizes)
        measured = table(output / "measurements.tsv")
        chain = table(output / "chain.tsv")
        cpp_images = []
        for n in sizes:
            for profile, opt in ((1, "O3"), (2, "Oz")):
                vive = output / f"ordinary-{n}-{profile}.so"
                cpp = controls / f"cpp-clang-{n}-{opt}.so"
                cpp_images.append(dict(nominal=n, level=opt, stripped_images_equal=(
                    vive.read_bytes() == cpp.read_bytes())))
        row = dict(revision=REVISIONS[role], measurements=measured, chains=chain,
                   original_measurements=original_matches("measurements", measured),
                   original_chains=original_matches("chain", chain),
                   images=json.loads((output / "image-pairs.json").read_text()),
                   clang_cpp_images=cpp_images, references=json.loads((output / "references.json").read_text()),
                   native_calls=sum(int(r["histories"]) for r in measured),
                   tools=(output / "tools.txt").read_text())
        result["issuers"][role] = row
        if role == "historical" and args.archived_products:
            row["retained_product_comparison"] = compare_products(
                args.archived_products, original_products(output, controls, sizes))
    if "before" in args.issuers and "after" in args.issuers:
        names = {name: folder for name, folder in original_products(directory / "after", controls, sizes).items()
                 if folder != controls and not name.startswith("chain-")}
        result["matched_issuer_products"] = compare_products(directory / "before", names)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--profile", choices=("bounded", "original"), default="bounded")
    p.add_argument("--issuers", choices=tuple(REVISIONS), nargs="+", default=list(REVISIONS))
    for role in REVISIONS:
        p.add_argument("--" + role + "-core", type=Path)
    p.add_argument("--archived-products", type=Path, help="retained original policy-size product directory")
    p.add_argument("--products", type=Path, help="keep the generated sources, objects and libraries here")
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/static-policy-size")
    p.add_argument("--lake", default="lake")
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--out", "--output", type=Path)
    args = p.parse_args()
    started = time.monotonic()
    if args.products:
        args.products.mkdir(parents=True, exist_ok=True)
        result = collect(args, args.products.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-static-policy-") as path:
            result = collect(args, Path(path))
    result["study_seconds"] = time.monotonic() - started
    text = json.dumps(result, separators=(",", ":")) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")
