"""Build the original six ordered-map mutation products in their two linked placements."""
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import argparse
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCE = "1c056f97bc8b7c0888e329b1d09fef9ce2c21847"
ISSUER = "36fcf7a4b4f21ea0eb89d5e94bda7c2223911d9f"
REGION = ("Open a mutable ordered-map iterator, edit a prefix or the whole range and close it. "
          "Construction and full ordered readback are outside the interval.")


def module(name, source):
    spec = spec_from_file_location(name, source)
    result = module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def prepare(repo, cache, lake):
    os.environ.setdefault("CC", "clang-18")
    os.environ.setdefault("RUSTC", "rustc")
    out = cache / "mutation"
    with issuer_lock(out):
        if (out / "profile.json").is_file():
            return out
        core = prepare_core(repo, cache, ISSUER)
        with issuer_lock(core.parent):
            if not all((core / ".lake/build/bin" / name).is_file() for name in ("vive", "nativeC")):
                subprocess.run([lake, "build", "vive", "nativeC"], cwd=core, check=True)
        tree = cache / "mutation-source"
        archive(repo, SOURCE, ["core/std", "core/runtime", "core/bench/btree-order",
                              "core/bench/btree-retain/cost.c"], tree)
        source_core = tree / "core"
        original = source_core / "bench/btree-order"
        sys.path.insert(0, str(original))
        recipe = module("historical_mutation", original / "mutate_perf.py")
        builder = module("ordered_bulk_builder", ROOT / "core/bench/btree-order/bulk_perf.py")
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            products = Path(temporary) / "products"
            builder.build(core, products, "mutate", recipe.shapes, recipe.digest, "ordered-mutate",
                          21473, REGION, families=("forward", "mixed"), source_core=source_core,
                          revisions=(SOURCE, ISSUER))
            for name in ("subjects", "bindings"):
                receipt = products / (name + ".json")
                receipt.write_text(receipt.read_text().replace(str(products), str(out)))
            products.rename(out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_ORDERED_MUTATION_CACHE", ".research-cache/benchmarks/ordered-mutation")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = parser.parse_args()
    print(prepare(args.repo.resolve(), args.cache.resolve(), args.lake))
