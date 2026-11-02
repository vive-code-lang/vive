"""Replay the seven AV1 Surface/Core source forms with the original compiler and header tape."""
import argparse
from contextlib import nullcontext
import fcntl
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
sys.path[:0] = [str(Path(__file__).resolve().parent), str(ROOT)]
from benchmarks.build import lake_for
from benchmarks.process_memory import RssLauncher
from benchmarks.studies.surface.artifacts.stage import AV1_CONTROLS, AV1_COSTS, ensure_binaries, stage
from pipeline import BASELINES, FIXTURE, TIMED_MODES, Pipeline

STUDY = "av1-header-costs"
SOURCE = "d2bd3e5998226a0e227f2ecf763beadd2c6c4829"
ISSUER = "497d8008c3667200bceb83e90b1275686588037c"


def toolchain(args):
    tools = {"clang": args.clang, "cxx": args.cxx, "rustc": args.rustc}
    return {key: shutil.which(name) or name for key, name in tools.items()}


def products(args, source, controls, tools):
    versions = {key: subprocess.check_output([value, "--version"], text=True).splitlines()[0]
                for key, value in tools.items()}
    version_tag = "-".join(re.search(r"\d+\.\d+(?:\.\d+)?", v)[0] for v in versions.values())
    target = args.cache / "products" / AV1_COSTS[:9] / AV1_CONTROLS[:9] / (
        platform.system() + "-" + platform.machine() + "-" + version_tag)
    target.parent.mkdir(parents=True, exist_ok=True)
    with (target.parent / (target.name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (target / "products.json").is_file():
            with TemporaryDirectory(dir=target.parent) as temp:
                directory = Path(temp) / "issued"
                start = perf_counter_ns()
                pipeline = Pipeline(source, directory, tools)
                result = pipeline.prepare(controls)
                result["prepare_wall_ns"] = perf_counter_ns() - start
                result["tools"] = versions
                result["commands"] = normalized(result["commands"], directory, source, controls)
                (directory / "products.json").write_text(json.dumps(result, indent=2) + "\n")
                directory.rename(target)
    return target, json.loads((target / "products.json").read_text())


def normalized(commands, work, source, controls):
    roots = ((str(work), "$RUNS"), (str(source), "$VIVE_ROOT"), (str(controls), "$BASELINES"))
    def path(value):
        for prefix, name in roots:
            value = value.replace(prefix, name)
        return value
    return [{**row, "argv": [path(x) for x in row["argv"]]} for row in commands]


def benchmark(args, source, controls, native, products_report, tools, work):
    pipeline = Pipeline(source, work, tools)
    history = pipeline.historical_grade()
    subjects = args.subject or [*pipeline.subjects, *BASELINES]
    if missing := set(subjects) - set(pipeline.subjects) - set(BASELINES):
        raise ValueError("Unknown AV1 subjects: " + ", ".join(sorted(missing)))
    modes = args.mode or TIMED_MODES
    original = args.profile == "original"
    repetitions = args.repetitions or (1000 if original else 32)
    rounds = args.rounds or (9 if original else 3)
    compiler_rounds = args.compiler_rounds if args.compiler_rounds is not None else (3 if original else 1)
    started = perf_counter_ns()
    compiler = [pipeline.compiler_trial(trial) for trial in pipeline.history["compiler_runs"]
                if trial["iteration"] < compiler_rounds and trial["subject"] in subjects]
    runtime = []
    tape = source / FIXTURE / "headers.bin"
    for iteration in range(rounds):
        # Preserve the original rotation among its seven arms. Alternate the placement of the two added controls.
        original_order = pipeline.subjects[iteration % 7:] + pipeline.subjects[:iteration % 7]
        order = [*original_order, *BASELINES] if iteration % 2 == 0 else [*reversed(BASELINES), *reversed(original_order)]
        for mode in modes:
            for subject in order:
                if subject not in subjects:
                    continue
                label = f"runtime-{iteration}-{mode}-{subject}"
                observation = json.loads(pipeline.call(label, [native / subject / (mode + "-bench"), tape, repetitions]))
                if observation["cases"] != 4381 or observation["calls"] != 4381 * repetitions:
                    raise ValueError(f"{label} did not consume the complete literal tape")
                runtime.append(dict(subject=subject, mode=mode, iteration=iteration, **observation))
    if len({row["checksum"] for row in runtime}) != 1:
        raise ValueError("Source forms and independent controls differ on the AV1 header tape")
    measured_ns = perf_counter_ns() - started
    if args.rss_control:
        observe_compiler_memory(pipeline, compiler, work, tools["clang"])
    groups = [{"subject": subject, "mode": mode,
               "median_ns_per_call": median(row["nanoseconds"] / row["calls"] for row in runtime
                                             if row["subject"] == subject and row["mode"] == mode)}
              for subject in subjects for mode in modes]
    compiler_medians = {subject: median(row["elapsed_seconds"] for row in compiler if row["subject"] == subject)
                        for subject in subjects if any(row["subject"] == subject for row in compiler)}
    return {"study": "surface-av1-header-costs", "profile": args.profile, "source": SOURCE, "issuer": ISSUER,
            "public_inputs": AV1_COSTS, "baseline_inputs": AV1_CONTROLS, "historical": history,
            "host": platform.platform(), "machine": platform.machine(), "cpu": args.cpu,
            "tools": products_report["tools"], "cold_prepare_wall_ns": products_report["prepare_wall_ns"],
            "measured_process_wall_ns": measured_ns, "tape_cases": 4381, "tape_repetitions": repetitions,
            "compiler_trials": compiler, "compiler_median_seconds": compiler_medians,
            "runtime": runtime, "runtime_median_ns_per_call": groups,
            "qualified": products_report["qualified"], "emitted_c_bytes": products_report["emitted_c_bytes"],
            "footprints": products_report["footprints"], "commands": normalized(pipeline.commands, work, source, controls)}


def observe_compiler_memory(pipeline, trials, work, cc):
    launcher = RssLauncher(work, cc)
    commands = {row["label"]: (i, row["argv"]) for i, row in enumerate(pipeline.commands)}
    for trial in trials:
        peaks = {}
        for label in trial["commands"]:
            index, argv = commands[label]
            original = work / "commands" / f"{index:03d}-{label}" / "stdout"
            stdout = subprocess.check_output(launcher.command(argv), cwd=pipeline.source)
            if stdout != original.read_bytes():
                raise ValueError(f"The native memory replay changed the output of {label}")
            peaks[label] = launcher.peak_bytes()
        trial["native_peak_rss_bytes"] = max(peaks.values())
        trial["native_stage_peaks_bytes"] = peaks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/surface-av1-costs")
    parser.add_argument("--sources", type=Path, help="prepared public Surface source cache")
    parser.add_argument("--lake", help="Lean 4.19.0 Lake executable")
    parser.add_argument("--clang", default=shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=shutil.which("clang++-18") or "clang++")
    parser.add_argument("--rustc", default=shutil.which("rustc") or "rustc")
    parser.add_argument("--profile", choices=("quick", "original"), default="quick")
    parser.add_argument("--subject", action="append", help="select one or more of the seven source forms, cpp or rust")
    parser.add_argument("--mode", choices=TIMED_MODES, action="append")
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--repetitions", type=int, help="complete passes over the 4,381-header tape per sample")
    parser.add_argument("--compiler-rounds", type=int, choices=range(4), metavar="0..3")
    parser.add_argument("--cpu", type=int, help="pin warm trials to one logical Linux CPU")
    parser.add_argument("--rss-control", action="store_true", help="remeasure compiler-stage peaks from a native launcher")
    parser.add_argument("--history-only", action="store_true", help="grade the retained timings without building")
    parser.add_argument("--prepare-only", action="store_true", help="issue and grade all native products without taking clocks")
    parser.add_argument("--artifacts", type=Path, help="retain the raw compiler stages, stdout and stderr in a new directory")
    parser.add_argument("--output", type=Path, help="write the complete observation JSON")
    args = parser.parse_args()
    if any(n is not None and n < 1 for n in (args.rounds, args.repetitions)):
        parser.error("--rounds and --repetitions must be positive")
    args.cache = args.cache.expanduser().resolve()
    args.sources = (args.sources or args.cache / "sources").expanduser().resolve()
    args.sources.mkdir(parents=True, exist_ok=True)
    with (args.sources / (AV1_COSTS[:9] + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for pin in (AV1_COSTS, AV1_CONTROLS):
            if not (args.sources / pin[:9] / "revision").is_file():
                if subprocess.run(["git", "-C", args.repo, "cat-file", "-e", pin], stderr=subprocess.DEVNULL).returncode:
                    subprocess.run(["git", "-C", args.repo, "fetch", "--depth=1", "--no-tags", "origin", pin], check=True)
        stage(args.repo, args.sources, [STUDY])
        if not args.history_only:
            lake = lake_for(args.sources / AV1_COSTS[:9] / "core", args.lake)
            ensure_binaries(args.sources, STUDY, lake)
    source = args.sources / AV1_COSTS[:9]
    controls = args.sources / AV1_CONTROLS[:9] / "benchmarks/studies/surface"
    tools = toolchain(args)
    with TemporaryDirectory(prefix="vive-av1-costs-") if args.artifacts is None else nullcontext(args.artifacts.resolve()) as temporary:
        work = Path(temporary)
        if args.history_only:
            result = Pipeline(source, work, tools).historical_grade()
        else:
            native, manifest = products(args, source, controls, tools)
            if args.prepare_only:
                result = {"products": str(native), "tools": manifest["tools"], "qualified": manifest["qualified"],
                          "prepare_wall_ns": manifest["prepare_wall_ns"], "emitted_c_bytes": manifest["emitted_c_bytes"]}
            else:
                if args.cpu is not None:
                    os.sched_setaffinity(0, {args.cpu})
                result = benchmark(args, source, controls, native, manifest, tools, work)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({"output": str(args.output), "runtime_rows": len(result.get("runtime", [])),
                          "compiler_rows": len(result.get("compiler_trials", [])), "qualified": result.get("qualified")}))
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
