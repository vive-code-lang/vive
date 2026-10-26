"""Build and measure the three frozen query-policy arms.

Run check.py against the saved trace executables before pilot or timing.
Public HTTP measurements live in public.py and are a separate tier.
"""

import argparse
from datetime import datetime, timezone
import itertools
import json
import math
import os
from pathlib import Path
import random
import shutil
import signal
import statistics
import subprocess
import time


ARMS = ("original", "scalar", "native")
PHASES = ("fresh", "initialized")


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")


def command(argv, directory, *, cwd, env=None, timeout=120, resume=False):
    if resume and directory.exists():
        record = json.loads((directory / "command.json").read_text())
        if (record["status"] != "complete" or record["exit"] != 0
                or record["argv"] != [str(arg) for arg in argv] or record["cwd"] != str(cwd)):
            raise RuntimeError(f"Cannot resume incomplete or different command: {directory}")
        if env is not None and any(env.get(key) != value
                                   for key, value in record.get("build_environment", {}).items()):
            raise RuntimeError(f"Cannot resume a different build environment: {directory}")
        return (directory / "stdout").read_text()
    directory.mkdir(parents=True, exist_ok=False)
    started = datetime.now(timezone.utc).isoformat()
    begin = time.monotonic()
    record = {"argv": [str(arg) for arg in argv], "cwd": str(cwd),
              "started_utc": started, "timeout_seconds": timeout, "status": "starting",
              "stdout": str(directory / "stdout"), "stderr": str(directory / "stderr")}
    if env is not None:
        record["build_environment"] = {key: env.get(key) for key in (
            "CARGO_TARGET_DIR", "CARGO_HOME", "CARGO_BUILD_JOBS", "CARGO_NET_OFFLINE",
            "RUSTC", "RUSTFLAGS", "RUSTC_WRAPPER", "CARGO_ENCODED_RUSTFLAGS", "CC")}
    save(directory / "command.json", record)
    with (directory / "stdout").open("wb") as out, (directory / "stderr").open("wb") as err:
        try:
            process = subprocess.Popen([str(arg) for arg in argv], cwd=cwd, env=env,
                                       stdout=out, stderr=err, start_new_session=True)
        except OSError as error:
            record.update(status="launch_error", error=str(error),
                          elapsed_seconds=time.monotonic() - begin)
            save(directory / "command.json", record)
            raise
        record.update(pid=process.pid, status="running")
        save(directory / "command.json", record)
        try:
            code = process.wait(timeout=timeout)
            record["status"] = "complete"
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
            record["status"] = "timeout"
    record.update(exit=code, elapsed_seconds=time.monotonic() - begin)
    save(directory / "command.json", record)
    if code:
        raise RuntimeError(f"Command exited {code}; see {directory / 'stderr'}")
    return (directory / "stdout").read_text()


def build(args):
    work = args.work.resolve()
    output = args.output.resolve()
    materialized = json.loads((work / "materialized.json").read_text())
    env = os.environ.copy()
    for name in list(env):
        if name.startswith("CARGO_PROFILE_") or name in (
            "RUSTC", "RUSTC_WORKSPACE_WRAPPER", "CARGO_ENCODED_RUSTFLAGS"):
            env.pop(name)
    env.update(CARGO_BUILD_JOBS=str(args.jobs), CARGO_NET_OFFLINE="true", CC=args.cc,
               RUSTFLAGS="", RUSTC_WRAPPER="")
    env["RUSTC"] = subprocess.check_output(
        ["rustup", "which", "--toolchain", "stable", "rustc"], text=True).strip()
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    toolchain = command(["rustc", "+stable", "-Vv"], output / "rustc", cwd=work, resume=args.resume)
    if "release: 1.99.1\n" not in toolchain:
        raise RuntimeError("The frozen study requires Rust 1.99.1")
    command(["cargo", "+stable", "-V"], output / "cargo", cwd=work, resume=args.resume)
    command([args.cc, "--version"], output / "clang", cwd=work, resume=args.resume)
    binaries = {}
    for arm in args.arms:
        source = Path(materialized["arms"][arm]["source"])
        env["CARGO_TARGET_DIR"] = str(Path(materialized["arms"][arm]["target"]))
        binaries[arm] = {}
        for mode in ("node", "trace", "audit"):
            argv = ["cargo", "+stable", "rustc", "--locked", "--offline", "--release", "-vv",
                    "-p", "query", "--example", "vive_query_policy",
                    "--message-format=json-render-diagnostics"]
            if mode != "node":
                argv += ["--", "--cfg", "query_policy_" + mode]
            stdout = command(argv, output / arm / ("build-" + mode), cwd=source, env=env,
                             timeout=7200, resume=args.resume)
            artifact = selected_executable(stdout, "vive_query_policy")
            binaries[arm][mode] = preserve(artifact, output / arm / mode)
        if not args.skip_cli:
            stdout = command(["cargo", "+stable", "build", "--locked", "--offline", "--release", "-vv",
                              "-p", "cli", "--bin", "defra", "--message-format=json-render-diagnostics"],
                             output / arm / "build-cli", cwd=source, env=env, timeout=7200,
                             resume=args.resume)
            artifact = selected_executable(stdout, "defra")
            binaries[arm]["defra"] = preserve(artifact, output / arm / "defra")
        save(output / "binaries.json", {"arms": binaries, "rustc": toolchain,
                                        "materialization": str(work / "materialized.json")})


def selected_executable(stdout, name):
    selected = []
    for line in stdout.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            # Cargo -vv includes build-script output alongside its JSON stream.
            continue
        if (message.get("reason") == "compiler-artifact"
                and message["target"]["name"] == name and message.get("executable")):
            selected.append(message["executable"])
    if len(selected) != 1:
        raise RuntimeError(f"Expected one {name} executable, received {selected}")
    return Path(selected[0])


def preserve(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, destination)
    if source.read_bytes() != destination.read_bytes():
        raise RuntimeError(f"Executable copy differs: {destination}")
    return {"path": str(destination), "cargo_executable": str(source),
            "bytes": destination.stat().st_size}


def load_binaries(path):
    return json.loads(path.read_text())["arms"]


def invoke(binary, case, phase, repetitions, directory, cpu):
    argv = [binary, case, phase, str(repetitions)]
    if cpu is not None:
        argv = ["taskset", "-c", str(cpu), *argv]
    result = json.loads(command(argv, directory, cwd=directory.parent))
    if result["completed"] != repetitions or result["case"] != case or result["phase"] != phase:
        raise RuntimeError(f"Incorrect work count in {directory}")
    return result


def cases(binary):
    return json.loads(subprocess.check_output([binary, "--list"], text=True))


def pilot(args):
    binaries = load_binaries(args.binaries)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    baseline = binaries["original"]["node"]["path"]
    repetitions = {}
    for case in cases(baseline):
        repetitions[case] = {}
        for phase in PHASES:
            samples = [invoke(baseline, case, phase, args.pilot_reps,
                              output / f"{case}-{phase}-{repeat}", args.cpu)
                       for repeat in range(3)]
            ns = statistics.median(sample["elapsed_ns"] / args.pilot_reps for sample in samples)
            count = min(args.max_reps, max(1, math.ceil(args.target_ms * 1_000_000 / ns)))
            if count > 1024:
                count = min(args.max_reps, math.ceil(count / 1024) * 1024)
            repetitions[case][phase] = count
    save(output / "repetitions.json", {"repetitions": repetitions, "cpu": args.cpu,
                                       "target_ms": args.target_ms, "max_reps": args.max_reps,
                                       "pilot_reps": args.pilot_reps, "excluded_from_timing": True})


def measure(args):
    binaries = load_binaries(args.binaries)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    repetitions = json.loads(args.repetitions.read_text())["repetitions"]
    rng = random.Random(args.seed)
    plan = []
    for case, phases in repetitions.items():
        for phase, count in phases.items():
            orders = list(itertools.permutations(ARMS)) * 4
            rng.shuffle(orders)
            for block, order in enumerate(orders):
                plan.append({"case": case, "phase": phase, "repetitions": count,
                             "block": block, "order": order})
    rng.shuffle(plan)
    save(output / "plan.json", {"seed": args.seed, "cpu": args.cpu, "blocks_per_cell": 24,
                               "cells": plan})
    with (output / "samples.jsonl").open("w") as log:
        for group in plan:
            reference = None
            for position, arm in enumerate(group["order"]):
                result = invoke(binaries[arm]["node"]["path"], group["case"], group["phase"],
                                group["repetitions"], output / "raw" /
                                f"{group['case']}-{group['phase']}-{group['block']:02}-{arm}", args.cpu)
                work = (result["digest"], result["rows_total"], result["next_calls_last"])
                if reference is None:
                    reference = work
                elif reference != work:
                    raise RuntimeError(f"Arms performed different work: {group}")
                result.update(arm=arm, block=group["block"], position=position)
                log.write(json.dumps(result) + "\n")
                log.flush()
    save(output / "complete.json", {"completed_groups": len(plan),
                                    "completed_samples": len(plan) * len(ARMS)})


def audit(args):
    binaries = load_binaries(args.binaries)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    repetitions = (json.loads(args.repetitions.read_text())["repetitions"]
                   if args.repetitions else None)
    results = []
    for arm in ARMS:
        for case in cases(binaries[arm]["audit"]["path"]):
            for phase in PHASES:
                count = repetitions[case][phase] if repetitions else 1
                result = invoke(binaries[arm]["audit"]["path"], case, phase, count,
                                output / f"{arm}-{case}-{phase}", args.cpu)
                result["arm"] = arm
                results.append(result)
    save(output / "allocations.json", {"scope": "Rust global allocator; separate from timings",
                                       "samples": results})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    builder = commands.add_parser("build")
    builder.add_argument("--work", type=Path, required=True)
    builder.add_argument("--output", type=Path, required=True)
    builder.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    builder.add_argument("--jobs", type=int, default=6)
    builder.add_argument("--cc", default="/usr/bin/clang-18")
    builder.add_argument("--cargo-home", type=Path)
    builder.add_argument("--skip-cli", action="store_true")
    builder.add_argument("--resume", action="store_true",
                         help="Reuse completed identical commands from a prior interrupted runner")
    builder.set_defaults(function=build)
    for name, function in (("pilot", pilot), ("measure", measure), ("audit", audit)):
        child = commands.add_parser(name)
        child.add_argument("--binaries", type=Path, required=True)
        child.add_argument("--output", type=Path, required=True)
        child.add_argument("--cpu", type=int, required=True)
        child.set_defaults(function=function)
        if name == "pilot":
            child.add_argument("--target-ms", type=float, default=100)
            child.add_argument("--max-reps", type=int, default=65536)
            child.add_argument("--pilot-reps", type=int, default=8)
        if name == "measure":
            child.add_argument("--repetitions", type=Path, required=True)
            child.add_argument("--seed", type=int, default=20261026)
        if name == "audit":
            child.add_argument("--repetitions", type=Path,
                               help="Use the same fixed work counts as the timing plan")
    args = parser.parse_args()
    args.function(args)


if __name__ == "__main__":
    main()
