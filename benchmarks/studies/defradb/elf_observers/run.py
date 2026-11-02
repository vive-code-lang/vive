#!/usr/bin/env python3
"""Inspect the original DefraDB CLI and numeric control ELF boundaries."""
import argparse
import contextlib
import fcntl
import importlib
import io
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[4]
REVIEW = "dab5e9b968d55ea0c5eabfc642de5db5e191b610"
PINS = {"go": "a19570c8200a4e4d98fb572183157e828379cb98", "rust": "53981f6b4b1b73bdcb5acfa793e49c1aeca01b14"}
REPOS = {"go": "sourcenetwork/defradb", "rust": "sourcenetwork/defradb.rs"}
NAMES = {"applications": ("defra-baseline-go", "defra-baseline-rust", "defra-linker-control", "defra-retained-families"),
         "numeric": ("defra-counter",)}
OPERATORS = ("experiments/artifacts.py", "experiments/compiler.py", "experiments/defra_counter.py",
             "experiments/defra_baseline.py", "experiments/retained_families.py", "examples/defra/int64_counter.vive")
NUMERIC_INPUTS = {"rust": ("crates/document/src/stored.rs", "crates/storage/src/backends/regolith/merge/mod.rs"),
                  "go": ("internal/core/crdt/counter.go",)}
RUST_ACTION = 40050283841
RUST_ARTIFACT = 12543643039


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def stage_operators(repo, directory):
    for name in OPERATORS:
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(git(repo, "show", f"{REVIEW}:{name}"))
    (directory / "docs/vive/results").mkdir(parents=True, exist_ok=True)


def upstream(name, cache, supplied):
    path = supplied or cache / "sources" / name
    if not supplied and not (path / ".git").is_dir():
        path.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "--quiet", path], check=True)
    if not supplied and subprocess.run(["git", "-C", path, "rev-parse", "--verify", "HEAD"],
                                       capture_output=True).returncode:
        git(path, "fetch", "--depth=1", f"https://github.com/{REPOS[name]}.git", PINS[name])
        git(path, "checkout", "--quiet", "--detach", "FETCH_HEAD")
    if git(path, "rev-parse", "HEAD").decode().strip() != PINS[name]:
        raise ValueError(f"{path} must contain {REPOS[name]} at {PINS[name]}")
    return path


def projection(elf):
    return {"file_bytes": elf["file_bytes"],
            "segments": [{key: segment[key] for key in ("kind", "flags", "file_bytes")} for segment in elf["segments"]]}


def select(name, record):
    if name in ("defra-baseline-go", "defra-baseline-rust"):
        arms = []
        for item in record["artifacts"]:
            arm = {"name": item["name"], "elf": projection(item["elf"])}
            if "symbol_attribution" in item:
                arm["symbol_attribution"] = {"unique_symbol_bytes": item["symbol_attribution"]["unique_symbol_bytes"]}
            arms.append(arm)
        return {"artifacts": arms}
    if name == "defra-counter":
        return {"artifacts": [{"profile": a["profile"], "elf": projection(a["elf"])} for a in record["artifacts"]],
                "rust_reference": {"elf": projection(record["rust_reference"]["elf"])}}
    if name == "defra-linker-control":
        return {"bytes_saved": record["bytes_saved"], "elf": projection(record["elf"])}
    return {"total_unique_symbol_bytes": record["total_unique_symbol_bytes"]}


def output_command(command, log, cwd, env):
    with log.open("w") as out:
        subprocess.run(command, stdout=out, stderr=subprocess.STDOUT, check=True, cwd=cwd, env=env)


def issue_applications(cache, sources):
    products = cache / "products"
    products.mkdir(exist_ok=True)
    marker = products / "build.json"
    if marker.is_file():
        return products
    logs = cache / "build-logs"
    logs.mkdir(exist_ok=True)
    target = (cache / "cargo-target").resolve()
    rust = {**os.environ, "CARGO_BUILD_JOBS": "2", "CARGO_TARGET_DIR": str(target),
            "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_TERMINAL_PROMPT": "0"}
    go = {**os.environ, "GOTOOLCHAIN": "go1.26.10", "GOMAXPROCS": "2", "GOFLAGS": "-p=2", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_TERMINAL_PROMPT": "0"}
    output_command(["make", "build", f"path={products/'go-cli-default'}", "VERSION_GITRELEASE=baseline-" + PINS["go"][:12]],
                   logs / "go-build.log", sources["go"], go)
    subprocess.run(["strip", "--strip-all", "-o", products / "go-cli-stripped", products / "go-cli-default"], check=True)
    base = ["--release", "--locked", "-p", "cli", "--bin", "defra"]
    for role, verb, flags in (("default", "build", []), ("symbols", "rustc", ["--", "-C", "strip=none"]),
                              ("icf-safe", "rustc", ["--", "-C", "link-arg=-Wl,--icf=safe"])):
        output_command(["cargo", "+1.98.0", verb, *base, *flags], logs / f"rust-{role}.log", sources["rust"], rust)
        shutil.copy2(target / "release/defra", products / ("rust-cli-" + role))
    for binary in sorted(products.glob("*-cli-*")):
        output_command([binary, "--help"], logs / (binary.name + "-help.log"), cache, os.environ)
    marker.write_text(json.dumps({"sources": PINS, "cargo": "1.98.0", "go": "1.26.10"}, indent=2) + "\n")
    return products


def applications(products, operators):
    from artifacts import inspect_elf
    from defra_baseline import attribution

    logs = operators / "experiments/out/defra-baseline/logs"
    logs.mkdir(parents=True, exist_ok=True)
    go = products / "go-cli-default"
    shipping, symbols = (products / ("rust-cli-" + role) for role in ("default", "symbols"))
    original, diagnostic = inspect_elf(shipping), inspect_elf(symbols)
    def code(path, elf):
        data = path.read_bytes()
        return {s["name"]: data[s["offset"]:s["offset"] + s["bytes"]] for s in elf["sections"] if s["flags"] & 4}
    if code(shipping, original) != code(symbols, diagnostic):
        raise ValueError("The supplied Rust diagnostic does not contain the shipping executable sections.")
    go_symbols = attribution(go, "go", logs / "go-cli-symbols.nm")
    rust_symbols = attribution(symbols, "rust", logs / "rust-cli-symbols.nm")
    rust = {"commit": PINS["rust"], "diagnostic_code_identity": True,
            "artifacts": [{"name": "Rust default CLI", "elf": original, "symbol_attribution": rust_symbols}]}
    result_dir = operators / "docs/vive/results"
    (result_dir / "defra-baseline-rust.json").write_text(json.dumps(rust))
    with contextlib.redirect_stdout(io.StringIO()):
        importlib.import_module("retained_families").main()
    icf = inspect_elf(products / "rust-cli-icf-safe")
    return {"defra-baseline-go": {"artifacts": [{"name": "Go upstream make CLI", "elf": inspect_elf(go),
                                                  "symbol_attribution": go_symbols},
                                                 {"name": "Go stripped control", "elf": inspect_elf(products / "go-cli-stripped")}]},
            "defra-baseline-rust": rust,
            "defra-retained-families": json.loads((result_dir / "defra-retained-families.json").read_text()),
            "defra-linker-control": {"bytes_saved": original["file_bytes"] - icf["file_bytes"], "elf": icf}}


def numeric(operators, sources, products, cache, clang):
    from artifacts import inspect_elf

    if products:
        arms = [{"profile": name, "elf": inspect_elf(products / (name + ".so"))} for name in ("dev", "size", "speed")]
        return {"defra-counter": {"artifacts": arms, "rust_reference": {"elf": inspect_elf(products / "rust-reference.so")}}}, {}
    for name, paths in NUMERIC_INPUTS.items():
        for relative in paths:
            dest = operators / ".research-cache" / ("defradb-" + name + "-baseline") / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(git(sources[name], "show", f"{PINS[name]}:{relative}"))
    tool_dir = cache / "numeric-tools"
    tool_dir.mkdir(exist_ok=True)
    rust = Path(subprocess.check_output(["rustc", "+1.98.0", "--print", "sysroot"], text=True).strip())
    for name in ("ld.lld", "wasm-ld"):
        link = tool_dir / name
        target = rust / "lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld" / name
        link.unlink(missing_ok=True)
        link.symlink_to(target)
    link = tool_dir / "clang"
    link.unlink(missing_ok=True)
    if clang:
        link.symlink_to(clang.resolve())
    env = {**os.environ, "PATH": str(tool_dir) + os.pathsep + os.environ["PATH"], "RUSTUP_TOOLCHAIN": "1.98.0",
           "PYTHONPATH": str(operators / "experiments")}
    output_command([sys.executable, operators / "experiments/defra_counter.py"], cache / "counter.log", operators, env)
    report = json.loads((operators / "docs/vive/results/defra-counter.json").read_text())
    witnesses = {"go_oracle_pairs": report["go_oracle"]["cases"], "rust_reference_pairs": report["rust_reference"]["cases"],
                 "pairs_per_target": {a["profile"]: a["pairs_per_target"] for a in report["artifacts"]},
                 "clang": subprocess.check_output(["clang", "--version"], text=True, env=env).splitlines()[0],
                 "rustc": subprocess.check_output(["rustc", "+1.98.0", "--version"], text=True, env=env).strip()}
    return {"defra-counter": report}, witnesses


def upstream_ci(cache):
    from artifacts import inspect_elf

    url = f"repos/{REPOS['rust']}/actions"
    run = json.loads(subprocess.check_output(["gh", "api", f"{url}/runs/{RUST_ACTION}"]))
    art = json.loads(subprocess.check_output(["gh", "api", f"{url}/artifacts/{RUST_ARTIFACT}"]))
    if run["head_sha"] != PINS["rust"] or run["conclusion"] != "success":
        raise ValueError("Unexpected upstream Rust CI revision or build outcome")
    if art["workflow_run"]["id"] != RUST_ACTION or art["name"] != "defra-x86_64-unknown-linux-gnu":
        raise ValueError("Unexpected upstream Rust CI product")
    product = cache / "upstream-rust-cli"
    if not product.exists():
        with tempfile.TemporaryFile() as zipped:
            subprocess.run(["gh", "api", f"{url}/artifacts/{RUST_ARTIFACT}/zip"], stdout=zipped, check=True)
            with zipfile.ZipFile(zipped) as contents:
                product.write_bytes(contents.read("defra"))
    return {"mode": "upstream CI artifact", "source": PINS["rust"], "workflow_run": RUST_ACTION,
            "artifact_id": RUST_ARTIFACT, "elf": projection(inspect_elf(product))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=NAMES)
    parser.add_argument("--repo", type=Path, default=ROOT, help="Vive Git store containing the published original measurement commit")
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/defradb-elf-observers")
    parser.add_argument("--go-source", type=Path)
    parser.add_argument("--rust-source", type=Path)
    parser.add_argument("--clang", type=Path, help="Clang for the four numeric artifacts")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--history", action="store_true")
    modes.add_argument("--products", type=Path, help="Inspect already-built named ELF products")
    modes.add_argument("--upstream-ci", action="store_true", help="Inspect the same-revision public Rust shipping artifact")
    modes.add_argument("--stage-only", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cache = args.cache.resolve()
    if not (args.history or args.stage_only or args.products or args.upstream_ci):
        if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
            parser.error("The original source-built ELF targets require Linux x86-64.")
    if args.history:
        records = {name: json.loads(git(args.repo, "show", f"{REVIEW}:docs/vive/results/{name}.json")) for name in NAMES[args.study]}
        result = {"mode": "original recorded fields", "review": REVIEW, "source_pins": PINS,
                  "records": {k: select(k, v) for k, v in records.items()}}
    else:
        cache.mkdir(parents=True, exist_ok=True)
        with (cache / "build.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            operators = cache / ("operators-" + args.study)
            stage_operators(args.repo, operators)
            sys.path.insert(0, str(operators / "experiments"))
            if args.upstream_ci:
                if args.study != "applications":
                    parser.error("--upstream-ci applies to the application study")
                result = upstream_ci(cache)
            else:
                sources = {} if args.products else {k: upstream(k, cache, getattr(args, k + "_source")) for k in PINS}
                if args.stage_only:
                    result = {"mode": "staged published source", "review": REVIEW, "source_pins": PINS,
                              "operators": list(OPERATORS)}
                else:
                    if args.study == "applications":
                        products = args.products or issue_applications(cache, sources)
                        records, witnesses = applications(products, operators), {"identical_rust_shipping_diagnostic_code": True}
                    else:
                        records, witnesses = numeric(operators, sources, args.products, cache, args.clang)
                    result = {"mode": "supplied ELF products" if args.products else "source-built ELF products",
                              "review": REVIEW, "source_pins": PINS, "witnesses": witnesses,
                              "records": {k: select(k, v) for k, v in records.items()}}
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        sys.stdout.write(encoded)


if __name__ == "__main__":
    main()
