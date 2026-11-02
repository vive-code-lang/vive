"""Rebuild the Core C and safe Rust emitters used by Regolith's key probes."""
import gzip
import json
import os
from pathlib import Path
import subprocess

from benchmarks.build import build_compiler
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock

HERE = Path(__file__).resolve().parent
HISTORY = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
STAGES = ("held", "tail", "selected")
FROZEN = {
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}


def source_tree(args, role):
    """Restore the Core source independently of which export tools are needed."""
    supplied = getattr(args, f"{role}_core", None)
    if supplied and all((supplied / ".lake/build/bin" / tool).is_file() for tool in ("nativeC", "nativeRust")):
        return supplied
    tree = args.cache / "issuers" / role
    core = tree / "core"
    with issuer_lock(tree):
        if not (tree / "source.json").exists():
            tree.mkdir(parents=True, exist_ok=True)
            revision = FROZEN.get(role, HISTORY["compiler_base"])
            archive(args.repo, revision, ["core"], tree)
            if role in STAGES:
                for stage in STAGES[:STAGES.index(role) + 1]:
                    delta = (HERE / "source/compiler" / f"{stage}.patch.gz").read_bytes()
                    apply_patch(tree, gzip.decompress(delta), "--whitespace=nowarn")
                revision = HISTORY["stages"][role]
            if supplied and (supplied / ".lake/build/bin/nativeC").is_file():
                head = subprocess.run(["git", "-C", supplied, "rev-parse", "HEAD"], capture_output=True, text=True)
                if head.returncode == 0 and head.stdout.strip() == revision:
                    subprocess.run(["cp", "-a", "--reflink=auto", supplied / ".lake", core / ".lake"], check=True)
            (tree / "source.json").write_text(json.dumps({"revision": revision}) + "\n")
    return core


def issuer(args, role, required=("nativeC", "nativeRust")):
    supplied = getattr(args, f"{role}_core", None)
    if supplied and all((supplied / ".lake/build/bin" / tool).is_file() for tool in required):
        return supplied
    core = source_tree(args, role)
    with issuer_lock(core / ".regolith-exports"):
        tools = core / ".lake/build/bin"
        if "nativeC" in required and not (tools / "nativeC").is_file():
            build_compiler(core, str(args.lake))
        if "nativeRust" in required and not (tools / "nativeRust").is_file():
            env = os.environ.copy()
            if os.path.dirname(str(args.lake)):
                env["PATH"] = str(Path(args.lake).resolve().parent) + os.pathsep + env["PATH"]
            subprocess.run([args.lake, "build", "nativeRust"], cwd=core, env=env, check=True)
    return core


def export(args, role, language):
    """Issue byte_compare from a common checked source within each comparison."""
    tool = "nativeC" if language == "c" else "nativeRust"
    core = issuer(args, role, (tool,))
    revision = FROZEN.get(role, HISTORY["checked_source"])
    input_dir = args.cache / "checked-inputs" / revision
    with issuer_lock(input_dir):
        if not (input_dir / "core/std/byte_order.vive").is_file():
            archive(args.repo, revision, ["core/std"], input_dir)
    standard = input_dir / "core/std"
    command = [core / ".lake/build/bin" / tool, "export", standard / "byte_order.vive", "byte_compare"]
    if language == "c":
        command.append("vive_cmp")
    return subprocess.check_output(command, cwd=core, env=os.environ | {"VIVE_STDLIB": str(standard)})
