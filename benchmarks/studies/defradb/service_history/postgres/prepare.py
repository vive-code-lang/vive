#!/usr/bin/env python3
"""Build the pinned PostgreSQL server with each HAVING splitter."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from crossings import CONTROLS, crossing

sys.path.insert(0, str(HERE.parent))
from upstream import RUST, application

HISTORY = json.loads((HERE / "history.json").read_text())
HANDLER = Path("crates/pg-compat/src/handler/query_aggregate.rs")
COHORTS = {"historical": ("stock", "previous", "selected"),
           "frozen": ("stock", "before", "after"),
           "all": ("stock", "previous", "selected", "before", "after")}


def frozen_export(core, work, role):
    expected = HISTORY["frozen_compilers"][role]
    marker = core.parent / "revision"
    actual = (marker.read_text().strip() if marker.is_file() else
              subprocess.check_output(["git", "-C", core, "rev-parse", "HEAD"], text=True).strip())
    if actual != expected:
        raise ValueError(f"{role} Core is {actual}, expected {expected}")
    with tempfile.TemporaryDirectory(dir=work) as temp:
        project = Path(temp)
        (project / "core").symlink_to(core, target_is_directory=True)
        module = project / "ports/defradb/sql_having/split.vive"
        module.parent.mkdir(parents=True)
        shutil.copyfile(HERE / "source/split.vive", module)
        native = core / ".lake/build/bin/nativeRust"
        return subprocess.check_output([native, "export", module, "having_split"])


def prepare_exports(cache, roles, cores):
    exports = cache / "exports"
    exports.mkdir(exist_ok=True)
    issuers = dict.fromkeys(x for role in roles for x in
                           (CONTROLS[role][:2] if role in CONTROLS else (role,)))
    for role in issuers:
        if role in ("previous", "selected"):
            shutil.copyfile(HERE / "source" / (role + ".rs"), exports / (role + ".rs"))
        elif role in ("before", "after"):
            core = cores[role]
            if core is None:
                raise ValueError(f"supply --{role}-core with the built nativeRust issuer")
            (exports / (role + ".rs")).write_bytes(frozen_export(core.resolve(), exports, role))
    for role in roles:
        if role in CONTROLS:
            (exports / (role + ".rs")).write_text(crossing(exports, role))
    return exports


def stage_handler(pristine, source, exports, role):
    if not source.is_dir():
        shutil.copytree(pristine, source)
    handler = source / HANDLER
    generated = handler.parent / "vive_having_generated.rs"
    shutil.copyfile(pristine / HANDLER, handler)
    if role == "stock":
        generated.unlink(missing_ok=True)
    else:
        subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "source/upstream.patch"],
                       cwd=source, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(source.parent)), check=True)
        shutil.copyfile(exports / (role + ".rs"), generated)
    return handler


def build(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    pristine = application(cache, args.rust_repo, args.rust_archive)
    roles = args.arm or COHORTS[args.cohort]
    exports = prepare_exports(cache, roles, {"before": args.before_core, "after": args.after_core})
    if args.sources_only:
        return {"rust_revision": RUST, "source": str(pristine), "exported_arms": [a for a in roles if a != "stock"]}
    source = cache / "server-application"
    target = (args.target_dir or cache / "target").resolve()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), RUSTUP_TOOLCHAIN=args.toolchain,
               CC=args.cc, CXX=args.cxx)
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    cmd = [args.cargo, "build", "--locked", "--release", "-p", "cli", "--bin", "defra",
           "--features", "postgres", "--jobs", str(args.jobs)]
    if args.offline:
        cmd.append("--offline")
    receipts = {}
    for role in roles:
        stage_handler(pristine, source, exports, role)
        product = cache / "products" / role
        product.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        with (product / "build.log").open("w") as log:
            subprocess.run(cmd, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        shutil.copy2(target / "release/defra", product / "defra")
        receipts[role] = {"binary": str(product / "defra"), "bytes": (product / "defra").stat().st_size,
                          "build_seconds": time.monotonic() - start}
    return {"rust_revision": RUST, "historical_compilers": HISTORY["historical_compilers"],
            "crossings": {role: CONTROLS[role] for role in roles if role in CONTROLS},
            "frozen_compilers": HISTORY["frozen_compilers"],
            "cargo": subprocess.check_output([args.cargo, "--version"], env=env, text=True).strip(),
            "rustc": subprocess.check_output(["rustc", "--version"], env=env, text=True).strip(),
            "cargo_args": cmd[1:], "products": receipts}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(".research-cache/benchmarks/defradb-services/postgres"))
    upstream = p.add_mutually_exclusive_group()
    upstream.add_argument("--rust-repo", type=Path, help="local Git store with the pinned upstream revision")
    upstream.add_argument("--rust-archive", type=Path, help="the pinned upstream GitHub tarball")
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cohort", choices=COHORTS, default="all")
    p.add_argument("--arm", action="append", choices=(*COHORTS["all"], *CONTROLS))
    p.add_argument("--cargo-home", type=Path)
    p.add_argument("--target-dir", type=Path)
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--toolchain", default="1.99.1")
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--offline", action="store_true")
    p.add_argument("--sources-only", action="store_true")
    args = p.parse_args()
    result = build(args)
    report = json.dumps(result, indent=2) + "\n"
    (args.cache / ("sources.json" if args.sources_only else "setup.json")).write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
