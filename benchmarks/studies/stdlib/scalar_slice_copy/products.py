"""Build the R90 range-copy clients from their original checked and native sources."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from benchmarks.build import build_compiler, lake_for
from benchmarks.studies.stdlib.source_marks import rust_188
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

SOURCE = "da0a53f36cf905c21b1e51241d37bf73f6b11e19"
PINS = {"historical": SOURCE, "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
        "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
FIXTURE = Path("core/bench/slice-range-transforms")
INPUTS = [str(FIXTURE / name) for name in
          ("copy_from_perf.py", "copy_from.vive.in", "copy_cost.c", "copy_cost.cpp", "copy_cost.rs")]
LIBRARY = "core/std/slice_range_transfer.vive"


def source(args, unified):
    target = args.cache / "inputs" / ("unified" if unified else "original")
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                archive(args.repo, SOURCE, [*INPUTS, "core/bench/slice-join/bulk/case.vive.in"], tree)
                restore_program(args.repo, SOURCE, LIBRARY, tree, unified=unified)
                if unified:
                    template = tree / "core/bench/slice-join/bulk/case.vive.in"
                    template.write_text(template.read_text().removeprefix("import storage\n"))
                original = tree / FIXTURE / "copy_from_perf.py"
                program = original.read_text()
                # The original producer queried the Git checkouts for its two provenance fields.
                # This runner materializes the pinned files without creating those checkouts.
                for name, variable in (("here", "COPY_SOURCE_REVISION"), ("issuer", "COPY_ISSUER_REVISION")):
                    program = program.replace(f"run(['git','-C',{name},'rev-parse','HEAD']).strip()",
                                              f"os.environ['{variable}']")
                (tree / FIXTURE / "clock_products.py").write_text(program)
                tree.rename(target)
    return target / FIXTURE / "clock_products.py"


def build(args, role):
    target = args.cache / "products" / role
    with issuer_lock(target):
        if (target / "profile.json").is_file():
            return target
        revision = PINS[role]
        core = getattr(args, role + "_core") or prepare_core(args.repo, args.cache, revision)
        core = core.resolve()
        binaries = core / ".lake/build/bin"
        if any(not (binaries / name).is_file() for name in ("nativeC", "vive")):
            lake = lake_for(core, args.lake)
            env = os.environ.copy()
            if os.path.dirname(lake):
                env["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + env["PATH"]
            if not (binaries / "nativeC").is_file():
                build_compiler(core, lake)
            if not (binaries / "vive").is_file():
                subprocess.run([lake, "build", "vive"], cwd=core, env=env, check=True)
        program = source(args, role == "after")
        env = os.environ | {"COPY_SOURCE_REVISION": SOURCE, "COPY_ISSUER_REVISION": revision,
                            "CC": args.cc, "CXX": args.cxx, "RUSTC": rust_188(args.rustc)}
        if target.exists():
            shutil.rmtree(target)
        try:
            subprocess.run([sys.executable, "-I", "-S", "-B", program, core, target], env=env, check=True)
        except BaseException:
            shutil.rmtree(target, ignore_errors=True)
            raise
    return target
