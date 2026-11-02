#!/usr/bin/env python3
"""Observe the original MPEG-4 recoder's Darwin workers and separate process clocks."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
PORT = ROOT / "ports/ffmpeg"
sys.path.insert(0, str(PORT))
from results.recode.diagnostics import bench as diagnostic
from results.recode.bench import CASES, arguments, command, make_input, mv_payload
from results.recode.hflip.bench import filtered_command
from recode.stock_check import planes

HISTORY = PORT / "results/recode/diagnostics"
SERIAL = "a096baad8cf1b459545ac04a481d6772cadd0fe6"
PARALLEL = "c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3"
HFLIP = "9e5bd7eff6890479ecba83b62c3e1c100e28e1a7"
REVISIONS = {"stock": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1",
             "serial": SERIAL, "parallel": PARALLEL, "hflip": HFLIP}
DEFAULTS = {
    "stock": "vive-media-img2dec-close-builtin/stock/ffmpeg",
    "serial": f"releases/{SERIAL}/public/vive-ffmpeg",
    "parallel": "parallel-promoted/public/vive-ffmpeg",
    "hflip": f"releases/{HFLIP}/public/vive-ffmpeg",
}


def historical():
    m5 = json.loads((HISTORY / "m5.json").read_text())
    threads = json.loads((HISTORY / "m5-threads.json").read_text())
    linux = json.loads((HISTORY / "linux/summary.json").read_text())
    roles = json.loads((HISTORY / "linux/roles.json").read_text())
    return {
        "classification": "archived original measurements",
        "darwin_threads": {key: threads[key] for key in ("fixture", "sample", "rows", "stats", "raw")},
        "darwin_process": {key: m5[key] for key in ("rounds", "rows", "qualification", "summary", "raw")},
        "linux_physical_core_affinity": linux,
        "linux_role_samples": dict(raw="linux/roles.json",
            runs=[dict(arm=r["arm"], exit=r["exit"], snapshots=len(r["snapshots"])) for r in roles]),
    }


def fixture(args, stock, folder):
    source = args.input or args.cache / "recode-bench/regenerated-fixtures" / (args.cohort + ".mkv")
    if args.input or source.is_file():
        return source.resolve()
    y4m = folder / (args.cohort + ".y4m")
    source = folder / (args.cohort + ".mkv")
    make_input(y4m, CASES[args.cohort])
    header, body = y4m.read_bytes().split(b"\n", 1)
    y4m.write_bytes(header.removesuffix(b"C420jpeg") + b"C420mpeg2\n" + body)
    subprocess.run([stock, "-y", "-v", "error", *arguments(y4m, source, threads=1)], check=True)
    return source


def observation(stock, path):
    profile = diagnostic.clocks(stock, path)
    extradata = subprocess.check_output([stock.with_name("ffprobe"), "-v", "error", "-show_data",
        "-show_entries", "stream=extradata", "-of", "json", path])
    return profile, json.loads(extradata), mv_payload(stock, path), planes(stock, path)


def qualify(commands, reference, stock, folder, case):
    expected = None
    for arm, argv in commands.items():
        with (folder / (arm + ".mkv")).open("wb") as stream:
            diagnostic.execute(argv, diagnostic.environment(), stream)
        observed = observation(stock, folder / (arm + ".mkv"))
        if arm == reference:
            expected = observed
            width, height, frames, _, _ = case
            stream, = expected[0]["streams"]
            if (stream["width"], stream["height"], len(expected[0]["packets"]), len(expected[3])) != (
                    width, height, frames, width * height * frames * 3 // 2):
                raise ValueError(f"{reference} output does not match the selected fixture")
        elif observed != expected:
            raise ValueError(f"{arm} output differs from {reference}")
    return dict(reference=reference, arms=list(commands), packets=len(expected[0]["packets"]),
                compressed_bytes=len(expected[2]), decoded_bytes=len(expected[3]),
                matched=["stream profile", "codec extradata", "packet clocks, sizes and flags",
                         "packet payload bytes", "decoded YUV420P planes"])


def sample_groups(groups, rounds, folder):
    from results.recode.diagnostics import threads
    process_rows, thread_rows, windows = [], [], []
    env = diagnostic.environment()
    for observed in (False, True):
        for block in range(1, rounds + 1):
            for group, commands in groups.items():
                order = list(commands)
                if block % 2 == 0:
                    order.reverse()
                for position, arm in enumerate(order, 1):
                    if observed:
                        raw = threads.sample(commands[arm], block, position, arm)
                        thread_rows.extend(dict(group=group, **row) for row in raw)
                        windows.append(dict(group=group, block=block, arm=arm, **threads.overlaps(raw)))
                    else:
                        clocks = diagnostic.timed(commands[arm], env)
                        process_rows.append(dict(group=group, block=block, position=position, arm=arm,
                                                 cpu_per_wall=clocks["cpu_ns"] / clocks["wall_ns"], **clocks))
    diagnostic.tsv(process_rows, folder / "process.tsv")
    diagnostic.tsv(thread_rows, folder / "threads.tsv")
    return process_rows, thread_rows, windows


def run(args, folder):
    if platform.system() != "Darwin":
        raise SystemExit("Darwin proc_pidinfo is required for a fresh observation. Use --history for the archived measurements.")
    selected = ["serial", "parallel", "hflip"] if args.profile == "all" else [args.profile]
    programs = {arm: (getattr(args, arm) or args.cache / DEFAULTS[arm]).resolve()
                for arm in ["stock", *selected]}
    for arm, exe in programs.items():
        if not exe.is_file():
            raise SystemExit(f"{arm} product is missing at {exe}. Supply --{arm} with the matching executable.")
    stock = programs["stock"]
    source = fixture(args, stock, folder)
    groups = {}
    plain = [arm for arm in selected if arm != "hflip"]
    if plain:
        groups["unfiltered"] = {arm: command(programs[arm], source) for arm in ["stock", *plain]}
    if "hflip" in selected:
        groups["hflip"] = {"stock-hflip": filtered_command(stock, source),
                           "hflip": filtered_command(programs["hflip"], source)}
    qualifications = {name: qualify(commands, next(iter(commands)), stock, folder, CASES[args.cohort])
                      for name, commands in groups.items()}
    started = datetime.now(timezone.utc).isoformat()
    process, raw, windows = sample_groups(groups, args.rounds, folder)
    medians = {}
    for group, commands in groups.items():
        reference = next(iter(commands))
        reference_rows = [r for r in process if r["arm"] == reference]
        for arm in commands:
            rows = [r for r in process if r["arm"] == arm]
            medians[arm] = {field: median(r[field] for r in rows)
                            for field in ("wall_ns", "user_ns", "system_ns", "cpu_ns", "cpu_per_wall")}
            medians[arm]["paired_wall_ratio_to_stock"] = median(
                row["wall_ns"] / baseline["wall_ns"] for row, baseline in zip(rows, reference_rows))
    return {
        "classification": "fresh bounded product replay",
        "host": dict(system=platform.platform(), cpu=subprocess.check_output(
            ["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()),
        "started_utc": started, "ended_utc": datetime.now(timezone.utc).isoformat(),
        "fixture": dict(cohort=args.cohort, geometry_frames_fps=CASES[args.cohort],
                        path=str(source), bytes=source.stat().st_size),
        "products": {arm: dict(path=str(exe), bytes=exe.stat().st_size, original_revision=REVISIONS[arm],
                               path_source="override" if getattr(args, arm) else "release cache")
                     for arm, exe in programs.items()},
        "original_observer_arms": ["stock", "serial"],
        "later_scheduler_arms": [arm for arm in selected if arm in ("parallel", "hflip")],
        "commands": {name: {arm: list(map(str, argv)) for arm, argv in commands.items()}
                     for name, commands in groups.items()},
        "qualification": qualifications, "rounds": args.rounds,
        "process": dict(method="Uninstrumented complete process, sequential child getrusage and wall clock",
                        raw="process.tsv", invocations=len(process), samples=process, medians=medians),
        "threads": dict(method="Separate invocations, original Darwin proc_pidinfo observer every 4 ms",
                        raw="threads.tsv", rows=len(raw), windows=windows),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--history", action="store_true", help="read the archived Darwin and Linux measurements")
    p.add_argument("--cohort", choices=("medium", "large"), default="medium")
    p.add_argument("--profile", choices=("all", "serial", "parallel", "hflip"), default="all")
    p.add_argument("--rounds", type=int, default=2)
    p.add_argument("--cache", type=Path)
    p.add_argument("--input", type=Path, help="the original left-sited Matroska fixture for the selected cohort")
    p.add_argument("--artifacts", type=Path, help="new directory for qualified media, raw samples and report")
    for arm in DEFAULTS:
        p.add_argument("--" + arm, type=Path)
    args = p.parse_args()
    if args.rounds < 1:
        p.error("--rounds must be positive")
    if not args.history and not args.cache:
        git_dir = subprocess.check_output(["git", "-C", ROOT, "rev-parse",
            "--path-format=absolute", "--git-common-dir"], text=True).strip()
        args.cache = Path(git_dir).parent / ".research-cache/ffmpeg"
    with tempfile.TemporaryDirectory(prefix="vive-recode-threads-") as temp:
        folder = args.artifacts.resolve() if args.artifacts else Path(temp)
        if args.artifacts:
            folder.mkdir(parents=True)
        report = historical() if args.history else run(args, folder)
        result = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        if args.artifacts:
            (folder / "report.json").write_text(result)
        print(result, end="")


if __name__ == "__main__":
    main()
