"""Replay the registered adaptive FFVHuff clock or check its captured native length tables."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
ROOT = FFMPEG.parents[2]
sys.path.insert(0, str(FFMPEG))
from reservation_products import studies


def timers(log):
    scopes = {}
    for line in log.decode().splitlines():
        if line.startswith("HF empty "):
            empty = int(line.split()[2])
        elif line.startswith("HF "):
            _, name, calls, inclusive, exclusive = line.split()
            scopes[name] = {"calls": int(calls), "inclusive_ns": int(inclusive),
                            "exclusive_ns": int(exclusive)}
    return {"empty_clock_ns": empty, "scopes": scopes}


def frame_profile(products, driver, media, frames, rounds, work):
    native = driver.encode(products / "plain/ffmpeg", media, frames)
    reference = subprocess.check_output(native)
    packet_command = driver.encode(products / "plain/ffmpeg", media, frames, "nut")
    packet = subprocess.check_output(packet_command)
    (work / "reference.nut").write_bytes(packet)
    for mode in ("whole", "sections"):
        observed = subprocess.run(driver.encode(products / mode / "ffmpeg", media, frames, "nut"),
                                  capture_output=True, check=True).stdout
        if observed != packet:
            raise ValueError(f"{mode} produced different FFVHuff packets")
    groups = []
    for number in range(rounds):
        group = {}
        order = ("whole", "sections") if number % 2 == 0 else ("sections", "whole")
        for mode in order:
            command = driver.encode(products / mode / "ffmpeg", media, frames)
            start = perf_counter_ns()
            result = subprocess.run(command, capture_output=True, check=True)
            wall = perf_counter_ns() - start
            if result.stdout != reference:
                raise ValueError(f"{mode} changed the frame CRC output")
            group[mode] = timers(result.stderr)
            group[mode]["process_wall_ns"] = wall
        whole, split = group["whole"]["scopes"]["frame_encode"], group["sections"]["scopes"]
        if whole["calls"] != frames or split["frame_encode"]["calls"] != frames:
            raise ValueError("observed frame callbacks differ from the requested frame count")
        adjusted = {name: max(0, row["exclusive_ns"] - group["sections"]["empty_clock_ns"] * row["calls"])
                    for name, row in split.items()}
        group["native_length_fraction"] = adjusted["huffman_length_model"] / sum(adjusted.values())
        group["callback_ns_per_frame"] = whole["inclusive_ns"] / frames
        group["nested_over_whole"] = split["frame_encode"]["inclusive_ns"] / whole["inclusive_ns"]
        groups.append(group)
    return {"frames": frames, "complete_packet_bytes": len(packet), "frame_crc_bytes": len(reference),
            "native_length_calls": groups[0]["sections"]["scopes"]["huffman_length_model"]["calls"],
            "native_length_fraction": median(g["native_length_fraction"] for g in groups),
            "callback_ns_per_frame": median(g["callback_ns_per_frame"] for g in groups),
            "nested_over_whole": median(g["nested_over_whole"] for g in groups), "groups": groups}


def check_planner(products, driver, media, frames, work):
    table_file = work / "native-tables.bin"
    table_file.write_bytes(b"")
    result = subprocess.run(driver.encode(products / "capture/ffmpeg", media, frames),
                            env=os.environ | {"VIVE_HUFF_TABLES": str(table_file)},
                            capture_output=True, check=True)
    plain = subprocess.check_output(driver.encode(products / "plain/ffmpeg", media, frames))
    if result.stdout != plain:
        raise ValueError("capturing the native tables changed the encoded frame CRC")
    observed = json.loads(subprocess.check_output([products / "planner", table_file], text=True))
    scopes = timers(result.stderr)["scopes"]
    if observed["matched_tables"] != scopes["huffman_length_model"]["calls"]:
        raise ValueError("standalone planner did not consume every captured table")
    return {"frames": frames, "native_length_calls": scopes["huffman_length_model"]["calls"],
            "captured_input_and_output_bytes": table_file.stat().st_size, **observed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("measurement", choices=("frame", "planner"))
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE", ROOT / ".research-cache/ffmpeg"))
    parser.add_argument("--origin", choices=("git", "official"), action="append")
    parser.add_argument("--frames", type=int, help="override the repeated clip length for a diagnostic")
    parser.add_argument("--rounds", type=int, help="paired frame groups (three quick, seven full)")
    parser.add_argument("--full", action="store_true", help="original 12-frame clip and both upstream sources")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--artifacts", type=Path, help="new output directory for packets, tables and report")
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    study = studies()["huffman-lengths"]
    driver = study.driver()
    frames = args.frames or (12 if args.full or args.measurement == "frame" else 4)
    rounds = args.rounds if args.rounds is not None else 7 if args.full else 3
    origins = args.origin or (("git", "official") if args.full else ("git",))
    with tempfile.TemporaryDirectory(prefix="vive-huffman-lengths-") as temp:
        work = args.artifacts.resolve() if args.artifacts else Path(temp) / "run"
        work.mkdir(parents=True, exist_ok=False)
        media = work / "yuv444p16le-352.raw"
        driver.pixels(media)
        result = {"measurement": args.measurement, "geometry": [352, 288],
                  "pixel_format": "yuv444p16le", "predictor": "plane", "adaptive_context": 1,
                  "source_frame_period": 4, "cpu": args.cpu, "origins": {}}
        for origin in origins:
            directory = work / origin
            directory.mkdir()
            products = study.output(args.cache) / origin
            if args.measurement == "planner":
                row = check_planner(products, driver, media, frames, directory)
            else:
                row = frame_profile(products, driver, media, frames, rounds, directory)
            row["product"] = json.loads((products / "registered.json").read_text())
            result["origins"][origin] = row
        rendered = json.dumps(result, indent=2) + "\n"
        (work / "report.json").write_text(rendered)
        print(rendered, end="")


if __name__ == "__main__":
    main()
