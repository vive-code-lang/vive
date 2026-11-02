"""Build the original Rust76 CLI and the same CLI with the five checked substitutions."""
import fcntl
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

from benchmarks.studies.defradb.common import PIN, ROOT
from benchmarks.toolchain_sources import archive

VIVE_PIN = "c76bca19f514173bc23c586e69dd2cda792f1247"
RUST_REMOTE = "https://github.com/sourcenetwork/defradb.rs.git"
BUILD = ["build", "--locked", "--profile", "super-dev", "-p", "cli", "--bin", "defra"]
ROLES = ("original", "candidate")


def add_build_options(parser):
    parser.add_argument("--repo", type=Path, default=ROOT, help="Vive Git checkout containing the public c76 source")
    parser.add_argument("--cache", type=Path, default=Path(os.getenv(
        "VIVE_RUST76_REPLICATION_CACHE", ROOT / ".research-cache/benchmarks/rust76-replication")))
    parser.add_argument("--rust-repo", type=Path, help="reuse a Git checkout of sourcenetwork/defradb.rs")
    parser.add_argument("--native-rust", type=Path, help="reuse nativeRust built at the recorded Vive revision")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cargo", default=os.environ.get("CARGO", "cargo"))
    parser.add_argument("--cargo-target", type=Path, help="reuse a dedicated Cargo target directory for both builds")
    parser.add_argument("--prepare-only", action="store_true", help="build and identify the two complete CLI programs")


def build(command, **kwargs):
    subprocess.run(command, check=True, stdout=sys.stderr, **kwargs)


def rust_source(args):
    if args.rust_repo:
        return args.rust_repo.resolve()
    repo = args.cache / "upstream.git"
    if not repo.exists():
        build(["git", "init", "--bare", repo])
    if subprocess.run(["git", "-C", repo, "cat-file", "-e", PIN + "^{commit}"],
                      stderr=subprocess.DEVNULL).returncode:
        build(["git", "-C", repo, "fetch", "--no-tags", "--depth=1", RUST_REMOTE, PIN])
    return repo


def prepare(args):
    directory = args.cache / f"{VIVE_PIN[:9]}-{PIN[:9]}-super-dev"
    directory.mkdir(parents=True, exist_ok=True)
    programs = {role: directory / ("defra-" + role) for role in ROLES}
    receipt = directory / "build.json"
    with (directory / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if receipt.is_file() and all(path.is_file() for path in programs.values()):
            return programs, json.loads(receipt.read_text()), "prepared source-built programs"
        repo = rust_source(args)
        target = (args.cargo_target or args.cache / "cargo-target").resolve()
        phases = {}
        with tempfile.TemporaryDirectory(dir=directory) as temporary:
            stage = Path(temporary)
            vive = stage / "vive"
            paths = ["ports/defradb"] if args.native_rust else ["ports/defradb", "core"]
            archive(args.repo, VIVE_PIN, paths, vive)
            issuer = args.native_rust
            if issuer is None:
                start = time.monotonic()
                build([args.lake, "build", "nativeRust"], cwd=vive / "core")
                phases["nativeRust"] = time.monotonic() - start
                issuer = vive / "core/.lake/build/bin/nativeRust"
            installer = runpy.run_path(str(vive / "ports/defradb/port.py"))["install"]
            for role in ROLES:
                tree = stage / role
                build(["git", "-C", repo, "worktree", "add", "--detach", tree, PIN])
                try:
                    if role == "candidate":
                        start = time.monotonic()
                        installer(tree, issuer.resolve())
                        phases["nine_exports_and_five_patches"] = time.monotonic() - start
                    start = time.monotonic()
                    build([args.cargo, *BUILD, "--target-dir", target], cwd=tree)
                    phases[role] = time.monotonic() - start
                    shutil.copy2(target / "super-dev/defra", stage / programs[role].name)
                finally:
                    build(["git", "-C", repo, "worktree", "remove", "--force", tree])
            info = {"vive_revision": VIVE_PIN, "rust_revision": PIN, "cargo_argv": BUILD,
                    "cargo_version": subprocess.check_output([args.cargo, "--version"], text=True).strip(),
                    "issuer": "supplied c76 nativeRust" if args.native_rust else "source-built nativeRust",
                    "phase_seconds": phases}
            record = stage / "build.json"
            record.write_text(json.dumps(info, indent=2) + "\n")
            for path in programs.values():
                os.replace(stage / path.name, path)
            os.replace(record, receipt)
    return programs, info, "source preparation"
