"""Issue and link the original checked, Rust and Clang++ timers from their Git sources."""
import importlib.util
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
from benchmarks.toolchain_sources import archive, issuer_lock
from benchmarks.studies.stdlib.sequence_regions import prepare as sequence
from run import FROZEN, historical


def source(repo, cache, family, pin, revision):
    target = cache / "sources" / family / pin / revision
    with issuer_lock(target):
        if target.is_dir():
            return target / "core"
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temp:
            tree = Path(temp) / "source"
            tree.mkdir()
            paths = ["core/std"]
            if family == "ordered":
                paths += ["core/bench/btree-order", "core/bench/btree-retain/cost.c"]
            elif family == "scalar":
                paths += ["core/bench/scalar-extend", "core/bench/vector-extend-within",
                          "core/bench/owned-vector/scoped_ir.py"]
            archive(repo, pin, paths, tree)
            inputs = ["core/runtime"]
            if family == "scalar":
                inputs.append("core/bench/slice-match/query-only/Worker.lean")
            # The source-name resolver imports the chosen compiler's Lean API.
            archive(repo, revision if revision in FROZEN.values() else pin, inputs, tree)
            changed = []
            if revision == FROZEN["after"]:
                for path in (tree / "core").rglob("*.vive"):
                    original = path.read_text()
                    adjusted = "".join(line for line in original.splitlines(keepends=True)
                                       if line.strip() != "import storage")
                    if adjusted != original:
                        path.write_text(adjusted)
                        changed.append(str(path.relative_to(tree)))
            (tree / "storage-spelling.json").write_text(json.dumps(changed, indent=2) + "\n")
            tree.rename(target)
    return target / "core"


def build(family, spec, revision, repo, cache, sdk, out):
    out.mkdir()
    subject = source(repo, cache, family, spec["subject"], revision)
    if family == "ordered":
        sys.path.insert(0, str(ROOT / "core/bench/btree-order"))
        from bulk_perf import build as bulk
        file = subject / "bench/btree-order/append_perf.py"
        operator = importlib.util.spec_from_file_location("original_append", file)
        append = importlib.util.module_from_spec(operator)
        operator.loader.exec_module(append)
        data, _ = historical(family)
        bulk(sdk, out / "clock", "append", append.shapes, append.digest, "ordered-append", 88031,
             data["config"]["region"], source_core=subject, revisions=(spec["subject"], revision))
    else:
        prior = source(repo, cache, "scalar-prior", spec["previous_library"], revision)
        # This subprocess builds a single edition. Supply its actual compiler pin
        # to the original source-accounting hook used by the marked-region builder.
        sequence.SOURCES["scalar-release"] = {**sequence.SOURCES["scalar-release"], "issuer": revision}
        ordinary = out / "ordinary"
        sequence.original_build("scalar-release", subject, sdk, subject, prior, ordinary)
        clock = subject / "bench/vector-extend-within/clock.py"
        sys.argv = [str(clock), str(sdk), str(ordinary / "products"), str(ordinary / "initialized"),
                    str(out / "clock"), "word"]
        runpy.run_path(str(clock), run_name="__main__")


def products(family, spec, revision, repo, cache, issuer_file):
    target = cache / "products" / family / revision
    with issuer_lock(target):
        if not target.exists():
            supplied = json.loads(issuer_file.read_text()) if issuer_file else {}
            sdk = sequence.compiler(repo, cache / "issuers", {"issuer": revision},
                                    Path(supplied[revision]["core"]) if revision in supplied else None)
            rust = os.environ.get("RUSTC") or subprocess.check_output(
                ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip()
            env = {**os.environ, "CC": os.environ.get("CC", "clang-18"),
                   "CXX": os.environ.get("CXX", "clang++-18"), "RUSTC": rust,
                   "LEAN_PATH": str(sdk / ".lake/build/lib/lean")}
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as temp:
                stage = Path(temp) / "products"
                subprocess.run([sys.executable, "-I", "-S", "-B", __file__, family, revision,
                                repo, cache, sdk, stage], env=env, check=True, stdout=sys.stderr)
                stage.rename(target)
    return target / "clock" / ("word" if family == "scalar" else "")


if __name__ == "__main__":
    family, revision, repo, cache, sdk, out = sys.argv[1:]
    data, _ = historical(family)
    try:
        build(family, data["source"], revision, Path(repo), Path(cache), Path(sdk), Path(out))
    except subprocess.CalledProcessError as exc:
        if exc.stderr:
            print(exc.stderr, file=sys.stderr)
        raise
