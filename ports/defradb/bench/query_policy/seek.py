"""Separate constructor-trace diagnostics for the public query-policy cases.

prepare copies materialized sources and records the two diagnostic-only edits.
build must run only after all normal arm builds finish and their CLIs are saved.
collect uses fresh fixture copies and emits public.py's accepted-seek receipt.
No command in this helper measures performance or changes a timing source tree.

Stages (run build only after the normal-build owner releases the targets):
  seek.py prepare --work ARMS --binaries BUILT/binaries.json --output DIAGNOSTIC
  seek.py build --output DIAGNOSTIC --cargo-home CARGO_HOME
  seek.py collect --output DIAGNOSTIC --public-work PUBLIC_WORK

The collector retains a slice of public.server's combined stdout/stderr log.
The distinguished JSON line is emitted by eprintln! in the constructor; other
process output in that same slice is preserved and is not counted as a trace.
"""

import argparse
import base64
import difflib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys


HERE = Path(__file__).resolve().parent
FEATURE = "query-policy-seek-trace"
PREFIX = "QUERY_POLICY_SEEK "
ARMS = ("original", "scalar", "native")
CARGO = "crates/query/Cargo.toml"
CURSOR = "crates/query/src/plan/cursor.rs"
ANCHOR = "        index_seek_active: bool,\n    ) -> Self {\n"
TRACE = '''        #[cfg(feature = "query-policy-seek-trace")]
        eprintln!("QUERY_POLICY_SEEK {}", serde_json::json!({
            "index_seek_active": index_seek_active,
            "beforeDocID": before.as_ref().map(|cursor| cursor.doc_id.as_str()),
            "direction": match direction {
                CursorDirection::Forward => "forward",
                CursorDirection::Backward => "backward",
            },
            "limit": limit,
        }));
'''


def sibling(name):
    spec = importlib.util.spec_from_file_location("query_policy_" + name, HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


public = sibling("public")
runner = sibling("run")


def prepare(args):
    materialized = public.load(args.work / "materialized.json")
    binaries = public.load(args.binaries)["arms"]
    args.output.mkdir(parents=True)
    arms = {}
    for arm in ARMS:
        source = Path(materialized["arms"][arm]["source"]).resolve()
        target = Path(materialized["arms"][arm]["target"]).resolve()
        timing = Path(binaries[arm]["defra"]["path"]).resolve()
        if not timing.is_file():
            raise FileNotFoundError(f"Normal saved CLI must exist before diagnostics: {timing}")
        if timing == target / "release/defra":
            raise ValueError("Save the timing CLI outside the reused Cargo target first")
        copied = args.output / arm / "source"
        shutil.copytree(source, copied, ignore=shutil.ignore_patterns(".git", "target"))
        # A second retained executable copy protects the normal binary even when
        # Cargo rewrites its target artifact during the later diagnostic build.
        saved = runner.preserve(timing, args.output / arm / "timing-cli")
        saved["copied_from"] = saved.pop("cargo_executable")
        changes = []
        for relative in (CARGO, CURSOR):
            path = copied / relative
            before = path.read_text()
            public.save(args.output / arm / "source-before" / (Path(relative).name + ".json"),
                        {"source_path": relative, "text": before})
            if relative == CARGO:
                if "[features]" in before or FEATURE in before:
                    raise ValueError(f"Unexpected existing feature table: {source / relative}")
                after = before + f"\n[features]\n{FEATURE} = []\n"
            else:
                if before.count(ANCHOR) != 1 or PREFIX in before:
                    raise ValueError(f"Unexpected CursorNode::new source: {source / relative}")
                after = before.replace(ANCHOR, ANCHOR + TRACE, 1)
            path.write_text(after)
            changes.extend(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                               fromfile="a/" + relative, tofile="b/" + relative))
        (args.output / arm / "diagnostic.patch").write_text("".join(changes))
        differences = []
        count = 0
        for path in copied.rglob("*"):
            if path.is_file():
                relative = path.relative_to(copied)
                count += 1
                if path.read_bytes() != (source / relative).read_bytes():
                    differences.append(str(relative))
        if sorted(differences) != sorted((CARGO, CURSOR)):
            raise ValueError(f"Unexpected diagnostic source differences: {differences}")
        arms[arm] = {"source": str(copied), "normal_source": str(source),
                     "target": str(target), "timing_binary": str(timing),
                     "retained_timing_copy": saved, "copied_files": count,
                     "source_differences": differences}
    public.save(args.output / "prepared.json", {
        "arms": arms, "feature": FEATURE, "normal_materialization": str(args.work / "materialized.json"),
        "normal_binaries": str(args.binaries), "invocation": args.invocation,
        "status": "Source-only diagnostic preparation; not built or run",
    })


def build(args):
    prepared = public.load(args.output / "prepared.json")
    group = "-".join(args.arms)
    evidence = args.output / "build" / group
    environment = os.environ.copy()
    for name in list(environment):
        if name.startswith("CARGO_PROFILE_") or name in (
                "RUSTC", "RUSTC_WORKSPACE_WRAPPER", "CARGO_ENCODED_RUSTFLAGS"):
            environment.pop(name)
    environment.update(CARGO_BUILD_JOBS=str(args.jobs), CARGO_NET_OFFLINE="true",
                       RUSTFLAGS="", RUSTC_WRAPPER="", CC=args.cc)
    if args.cargo_home:
        environment["CARGO_HOME"] = str(args.cargo_home.resolve())
    rustc = runner.command(["rustup", "which", "--toolchain", "stable", "rustc"],
                           evidence / "rustc-path", cwd=args.output).strip()
    environment["RUSTC"] = rustc
    version = runner.command([rustc, "-Vv"], evidence / "rustc", cwd=args.output)
    if "release: 1.99.1\n" not in version:
        raise ValueError("The matched arm protocol requires Rust1.99.1")
    runner.command(["cargo", "+stable", "-V"], evidence / "cargo", cwd=args.output)
    runner.command([args.cc, "--version"], evidence / "cc", cwd=args.output)
    binaries = {}
    for arm in args.arms:
        record = prepared["arms"][arm]
        timing = Path(record["timing_binary"])
        retained = Path(record["retained_timing_copy"]["path"])
        if timing.read_bytes() != retained.read_bytes():
            raise ValueError(f"Normal timing CLI changed after diagnostic preparation: {timing}")
        environment["CARGO_TARGET_DIR"] = record["target"]
        argv = ["cargo", "+stable", "build", "--locked", "--offline", "--release", "-vv",
                "-p", "cli", "--bin", "defra", "--features", "query/" + FEATURE,
                "--message-format=json-render-diagnostics"]
        stdout = runner.command(argv, evidence / arm, cwd=Path(record["source"]),
                                env=environment, timeout=args.build_timeout)
        selected = runner.selected_executable(stdout, "defra")
        binaries[arm] = runner.preserve(selected, args.output / arm / "diagnostic-cli")
        if timing.read_bytes() != retained.read_bytes():
            raise ValueError(f"Diagnostic build changed the saved timing CLI: {timing}")
    result = {
        "arms": binaries, "feature": FEATURE, "rustc": version,
        "target_reuse": "Reuses each arm's target only after normal saved CLIs exist",
        "invocation": args.invocation,
    }
    public.save(args.output / f"diagnostic-binaries-{group}.json", result)
    if set(args.arms) == set(ARMS):
        public.save(args.output / "diagnostic-binaries.json", result)


def collect(args, arms=ARMS):
    prepared = public.load(args.output / "prepared.json")
    binaries = public.load(args.output / "diagnostic-binaries.json")["arms"]
    if set(prepared["arms"]) != set(arms) or set(binaries) != set(arms):
        raise ValueError("Diagnostic inputs must contain exactly the requested arms")
    validated = public.load(args.public_work / "validated.json")
    cases = [case for case in public.load(args.public_work / "cases.json") if case["seek"] is not None]
    if len(cases) != 6:
        raise ValueError("This fixed protocol requires six public cursor cases")
    evidence_root = args.output / "observations"
    evidence_root.mkdir()
    observations = []
    for arm in arms:
        timing = prepared["arms"][arm]["timing_binary"]
        if validated["binaries"][arm] != timing:
            raise ValueError(f"Public validation used another timing binary for {arm}")
        for case in cases:
            evidence = evidence_root / arm / case["name"]
            store = evidence / "store"
            public.clone_fixture(args.public_work, store)
            diagnostic = Path(binaries[arm]["path"])
            with public.server(diagnostic, store, evidence, args.timeout) as (process, connection):
                log = evidence / "server.log"
                before_offset = log.stat().st_size
                try:
                    actual, _, _, _ = public.query(connection, case["query"])
                finally:
                    after_offset = log.stat().st_size
                    raw = log.read_bytes()[before_offset:after_offset]
                    (evidence / "constructor-log-slice.log").write_bytes(raw)
                public.save(evidence / "response.json", {"query": case["query"], "actual": actual})
                public.check(actual, case, evidence / "result-failure.json")
                lines = [line[len(PREFIX):] for line in raw.decode().splitlines() if line.startswith(PREFIX)]
                if len(lines) != 1:
                    raise ValueError(f"Expected one target CursorNode constructor, found {len(lines)}: {log}")
                trace = json.loads(lines[0])
                before = case["before"]
                doc_id = None if before is None else json.loads(base64.urlsafe_b64decode(
                    before + "=" * (-len(before) % 4)))["d"]
                limit = int(re.search(r",last:(\d+)", case["query"])[1])
                expected = {"index_seek_active": case["seek"], "beforeDocID": doc_id,
                            "direction": "backward", "limit": limit}
                public.save(evidence / "trace.json", {
                    "actual": trace, "expected": expected, "pid": process.pid,
                    "log_start_byte": before_offset, "log_end_byte": after_offset,
                    "combined_log_slice": str(evidence / "constructor-log-slice.log"),
                })
                if not public.same_json(trace, expected):
                    raise AssertionError(f"Constructor observation differs: {evidence / 'trace.json'}")
                observation = {"arm": arm, "case": case["name"], "query": case["query"],
                               "timing_binary": timing, "diagnostic_binary": str(diagnostic),
                               "accepted_seek": trace["index_seek_active"],
                               "evidence": str(evidence / "trace.json"),
                               "method": "Feature-gated CursorNode::new stderr; one target request",
                               "pid": process.pid}
            observations.append(observation)
            public.save(evidence / "observation.json", observation)
            public.save(args.output / "seek-proof.partial.json", {"observations": observations})
            shutil.rmtree(store)
    public.save(args.output / "seek-proof.json", {
        "observations": observations, "count": len(observations),
        "prepared": str(args.output / "prepared.json"),
        "builds": str(args.output / "diagnostic-binaries.json"),
        "public_validation": str(args.public_work / "validated.json"),
        "scope": "Diagnostic copies only; not a performance measurement",
        "invocation": args.invocation,
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    source = commands.add_parser("prepare")
    source.add_argument("--work", type=Path, required=True, help="Normal materialized work directory")
    source.add_argument("--binaries", type=Path, required=True, help="run.py's saved binaries.json")
    source.set_defaults(function=prepare)
    compiler = commands.add_parser("build", help="Run after normal builds release their Cargo targets")
    compiler.add_argument("--cargo-home", type=Path)
    compiler.add_argument("--jobs", type=int, default=4)
    compiler.add_argument("--cc", default="/usr/bin/clang-18")
    compiler.add_argument("--build-timeout", type=int, default=7200)
    compiler.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    compiler.set_defaults(function=build)
    observer = commands.add_parser("collect")
    observer.add_argument("--public-work", type=Path, required=True)
    observer.add_argument("--timeout", type=float, default=30)
    observer.set_defaults(function=collect)
    for command in (source, compiler, observer):
        command.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output = args.output.resolve()
    args.invocation = [sys.executable, *sys.argv]
    for field in ("work", "binaries", "public_work"):
        if hasattr(args, field):
            setattr(args, field, getattr(args, field).resolve())
    try:
        args.function(args)
    except Exception as error:
        public.save(args.output / f"{args.mode}-failure.json", {
            "invocation": args.invocation, "error": repr(error),
        })
        raise


if __name__ == "__main__":
    main()
