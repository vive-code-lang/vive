"""Restore the two historical source revisions and compile the original registered callers."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock
from benchmarks.studies.core.export_placement import prepare as placement

INPUTS = json.loads((HERE / "inputs.json").read_text())
PACKAGE = Path("ports/ffmpeg/mjpeg/jpegls_context")
OPERATORS = Path("ports/ffmpeg/mjpeg/mjpeg_tables")


def source(repo, cache, role):
    record = INPUTS[role]
    dest = cache / "sources" / role
    with issuer_lock(dest):
        if not dest.is_dir():
            with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                archive(repo, record["base"], record["files"], tree)
                subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / (role + ".patch")],
                               cwd=tree, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)
                (tree / "revision").write_text(record["original"] + "\n")
                tree.rename(dest)
    return dest


def emit(cache, operator, core, lake, native):
    if native is None:
        native = core / ".lake/build/bin/nativeC"
        with issuer_lock(native):
            if not native.is_file():
                subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
    pkg = operator / PACKAGE
    sys.path.insert(0, str(operator / "ports/ffmpeg"))
    spec = importlib.util.spec_from_file_location("adaptive_context", pkg / "build.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    ordinary = cache / "headers/contexts/default"
    with issuer_lock(ordinary):
        if not ordinary.is_dir():
            with tempfile.TemporaryDirectory(dir=ordinary.parent) as temporary:
                link = Path(temporary) / "link"
                build.library(link, core, native, "clang-18", local_exports=True)
                link.rename(ordinary)
    root = cache / "headers/contexts/root"
    with issuer_lock(root):
        if not root.is_dir():
            with tempfile.TemporaryDirectory(dir=root.parent) as temporary:
                link = Path(temporary) / "link"
                shutil.copytree(ordinary, link)
                checked = link / "jpegls_context_adapter_exports/checked.h"
                checked.write_text(placement.hint(checked.read_text(), "vv_local_16_vive_jls_regular_p_0"))
                link.rename(root)
    return {"ordinary": ordinary, "root_hint": root}


def sdks(cache, archive_path, jobs):
    return {role: placement.sdk(cache, package, variant, archive_path, programs=True, jobs=jobs)
            for role, package, variant in (("stock", "stock", "default"),
                                           ("prior", "contexts", "default"),
                                           ("vive", "contexts", "root"))}

