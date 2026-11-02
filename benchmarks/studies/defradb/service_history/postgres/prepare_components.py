#!/usr/bin/env python3
"""Prepare the isolated HAVING splitter and upstream grouped-response encoder."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import COHORTS, HERE, HISTORY, RUST, application, prepare_exports, stage_handler
from crossings import CONTROLS

SOURCE = HERE / "source"


def splitters(args, product, exports, roles, env):
    for role in roles:
        root = product / role
        root.mkdir(exist_ok=True)
        if role != "cpp":
            binding = "stock_binding.rs" if role == "stock" else "checked_binding.rs"
            shutil.copyfile(SOURCE / binding, root / "binding.rs")
            if role != "stock":
                shutil.copyfile(exports / (role + ".rs"), root / "generated.rs")
        for target in ("generic", "native"):
            out = root / target
            out.mkdir(exist_ok=True)
            if role == "cpp":
                flags = ["-march=native"] if target == "native" else []
                command = [args.cxx, "-O3", "-std=c++20", "-shared", "-fPIC", *flags,
                           SOURCE / "splitter.cpp", "-o", out / "impl.so"]
            else:
                flags = ["-Ctarget-cpu=native"] if target == "native" else []
                command = [args.rustc, "--edition=2021", "--crate-type=cdylib", "-Copt-level=3",
                           "-Cpanic=abort", *flags, root / "binding.rs", "-o", out / "impl.so"]
            subprocess.run(command, env=env, check=True)
            subprocess.run([args.cc, "-O3", SOURCE / "splitter_timer.c", "-L", out,
                            "-Wl,-rpath,$ORIGIN", "-l:impl.so", "-o", out / "bench"], env=env, check=True)


def encoders(args, product, exports, roles, env):
    cache = args.cache.resolve()
    pristine = application(cache, args.rust_repo, args.rust_archive)
    source = cache / "encoder-application"
    target = (args.target_dir or cache / "encoder-target").resolve()
    env = dict(env, CARGO_TARGET_DIR=str(target), CC=args.cc, CXX=args.cxx)
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    command = [args.cargo, "test", "--locked", "--no-run", "--release", "-p", "pg-compat", "--lib",
               "--message-format=json-render-diagnostics", "--jobs", str(args.jobs)]
    if args.offline:
        command.append("--offline")
    for role in roles:
        handler = stage_handler(pristine, source, exports, role)
        with handler.open("ab") as file:
            file.write(b"\n" + (SOURCE / "encoder.rs").read_bytes())
        out = product / role
        out.mkdir(exist_ok=True)
        with (out / "build.log").open("w") as log, (out / "cargo.jsonl").open("w") as artifacts:
            subprocess.run(command, cwd=source, env=env, stdout=artifacts, stderr=log, check=True)
        with (out / "cargo.jsonl").open() as rows:
            binary, = (a["executable"] for line in rows if (a := json.loads(line)).get("executable")
                       and a["target"]["name"] == "pg_compat")
        shutil.copy2(binary, out / "encoder")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("component", choices=("splitter", "encoder"))
    p.add_argument("--cache", type=Path, default=Path(".research-cache/benchmarks/defradb-services/postgres"))
    upstream = p.add_mutually_exclusive_group()
    upstream.add_argument("--rust-repo", type=Path)
    upstream.add_argument("--rust-archive", type=Path)
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cohort", choices=COHORTS, default="all")
    p.add_argument("--arm", choices=(*COHORTS["all"], "cpp", *CONTROLS), action="append")
    p.add_argument("--diagnose", action="store_true", help="build the scan, equality and entry crossings")
    p.add_argument("--toolchain", default="1.99.1")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--target-dir", type=Path)
    p.add_argument("--cargo-home", type=Path)
    p.add_argument("--offline", action="store_true")
    p.add_argument("--jobs", type=int, default=8)
    args = p.parse_args()
    roles = args.arm or list(COHORTS[args.cohort]) + (["cpp"] if args.component == "splitter" else [])
    if args.diagnose:
        roles = list(dict.fromkeys([*roles, *CONTROLS]))
    if "cpp" in roles and args.component == "encoder":
        p.error("the grouped-response encoder is an upstream Rust application component")
    cache = args.cache.resolve()
    product = cache / args.component
    product.mkdir(parents=True, exist_ok=True)
    exports = prepare_exports(cache, roles, {"before": args.before_core, "after": args.after_core})
    env = dict(os.environ, RUSTUP_TOOLCHAIN=args.toolchain)
    (splitters if args.component == "splitter" else encoders)(args, product, exports, roles, env)
    report = {"component": args.component, "arms": roles, "application": RUST,
              "crossings": {role: CONTROLS[role] for role in roles if role in CONTROLS},
              "historical_compilers": HISTORY["historical_compilers"], "frozen_compilers": HISTORY["frozen_compilers"],
              "toolchains": {name: subprocess.check_output([command, "--version"], env=env, text=True).splitlines()[0]
                             for name, command in (("rustc", args.rustc), ("clang", args.cc), ("clang++", args.cxx))}}
    text = json.dumps(report, indent=2) + "\n"
    (product / "setup.json").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
