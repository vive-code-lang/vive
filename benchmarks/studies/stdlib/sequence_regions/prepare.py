"""Build the original collection clients and the independent C++/Rust comparators."""
from pathlib import Path
import importlib
import json
import os
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, retained_product_cache

SOURCES = json.loads((HERE / "sources.json").read_text())


def source_tree(repo, cache, revision, suite):
    target = cache / "sources" / (revision + "-" + suite)
    with issuer_lock(target):
        if not (target / "revision").is_file():
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                paths = ["core/std", "core/runtime", "core/bench/owned-vector/scoped_ir.py",
                         "core/bench/slice-match/query-only/Worker.lean", "core/bench/" + suite]
                archive(repo, revision, paths, tree)
                (tree / "revision").write_text(revision + "\n")
                tree.rename(target)
    return target / "core"


def compiler(repo, cache, spec, supplied):
    if supplied:
        return supplied.resolve()
    patch = HERE / "source/scalar-append-issuer.patch" if "issuer_base" in spec else None
    core = prepare_core(repo, cache, spec["issuer"], base=spec.get("issuer_base"), patch=patch)
    with issuer_lock(core):
        if not all((core / ".lake/build/bin" / exe).is_file() for exe in ("vive", "nativeC")):
            subprocess.run(["lake", "build", "nativeC", "vive"], cwd=core, check=True, stdout=sys.stderr)
    return core


def original_build(edition, source, issuer, library, previous, out):
    spec = SOURCES[edition]
    kind = spec["kind"]
    suite = "sequence-resize" if kind.startswith("resize") else "vector-extend-within"
    driver = source / "bench" / suite
    if kind == "scalar":
        driver = library / "bench" / suite
    sys.path.insert(0, str(driver))
    module = importlib.import_module("cost" if kind.startswith("resize") else "perf")
    execute = module.run
    revisions = {str(source): spec["measured_source"], str(issuer): spec["issuer"]}
    if library:
        revisions[str(library)] = spec["library"]
    if previous:
        revisions[str(previous)] = spec["previous_library"]

    def run(argv, *args, **kwargs):
        # The original producer records Git provenance for its three input trees.
        # Materialized source snapshots carry the immutable revision selected above.
        if argv[0] == "git" and list(map(str, argv[3:])) == ["rev-parse", "HEAD"]:
            return revisions[str(argv[2])]
        return execute(argv, *args, **kwargs)

    module.run = run
    if kind == "scalar":
        script = source / "bench/scalar-extend/vector.py"
        sys.argv = [str(script), "build", str(issuer), str(library), str(out)]
        if previous:
            sys.argv.append(str(previous))
        runpy.run_path(str(script), run_name="__main__")
    elif kind == "within":
        module.build(issuer, out)
    elif kind == "resize":
        module.build(issuer, out)
    elif kind == "resize-owners":
        module.build(issuer, out, ("owner",))
    else:
        module.build(issuer, out, repeated_words=True)


def products(edition, repo, cache, supplied=None):
    spec = SOURCES[edition]
    destination = cache / "products" / edition
    if "issuer_base" in spec and not supplied:
        cache = retained_product_cache(cache, [(spec["issuer"], HERE / "source/scalar-append-issuer.patch")], destination)
        destination = cache / "products" / edition
    with issuer_lock(destination):
        if not destination.is_dir():
            core = compiler(repo, cache, spec, supplied)
            suite = "scalar-extend" if spec["kind"] == "scalar" else "vector-extend-within" if spec["kind"] == "within" else "sequence-resize"
            source = source_tree(repo, cache, spec["source"], suite)
            library = source_tree(repo, cache, spec["library"], "vector-extend-within") if "library" in spec else None
            previous = source_tree(repo, cache, spec["previous_library"], "vector-extend-within") if "previous_library" in spec else None
            destination.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
                built = Path(temporary) / "products"
                rust = os.environ.get("RUSTC") or subprocess.check_output(
                    ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
                environment = {**os.environ, "CC": os.environ.get("CC", "clang-18"),
                               "CXX": os.environ.get("CXX", "clang++-18"), "RUSTC": rust,
                               "LEAN_PATH": str(core / ".lake/build/lib/lean")}
                subprocess.run([sys.executable, __file__, edition, source, core, str(library or ""),
                                str(previous or ""), built], check=True, env=environment, stdout=sys.stderr)
                built.rename(destination)
    return destination


if __name__ == "__main__":
    edition, src, sdk, library, previous, target = sys.argv[1:]
    original_build(edition, Path(src), Path(sdk), Path(library) if library else None,
                   Path(previous) if previous else None, Path(target))
