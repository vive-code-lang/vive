#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the retained registered format clients and standalone FFprobe products."""
import argparse
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
from run import execute, summarize


def module(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def output(command):
    return subprocess.run(command, check=True, capture_output=True).stdout


def process_case(label, commands, expected, units, unit, rounds, work):
    for arm, command in commands.items():
        if output(command) != expected:
            raise ValueError(f"{label}: {arm} output differs from the qualified bytes")
    orders = list(itertools.permutations(commands))
    samples = []
    for block in range(rounds):
        for position, arm in enumerate(orders[block % len(orders)]):
            destination = work / "stdout"
            sample = execute(commands[arm], destination)
            if destination.read_bytes() != expected:
                raise ValueError(f"{label}: {arm} changed its output during timing")
            sample.update(round=block, position=position, arm=arm)
            samples.append(sample)
    return {"case": label, "units": units, "unit": unit, "qualified_output_bytes": len(expected),
            "samples": samples, "summary": summarize(samples, "stock", units) if samples else {}}


def probe(products, sources, work, rounds):
    source = sources / "probe-stream/ports/ffmpeg/probe"
    bench = module("historical_probe_bench", source / "bench.py")
    streaming = module("historical_stream_check", source / "stream_check.py")
    programs = {"stock": products / "probe-stock/ffprobe", "before": products / "probe-after/vive-ffprobe",
                "after": products / "probe-stream/vive-ffprobe"}
    # Fork the memory trials before materializing the throughput inputs in this process.
    resources = streaming.check(programs["stock"], programs["after"], programs["before"], work)
    # The benchmark publishes five columns in FFprobe's packet-field order.
    qualified = []
    for size in (65536, 16777216):
        pcm = work / "stereo.s16le"
        pcm.write_bytes(bytes(range(256)) * (size // 256))
        args = [*streaming.OPTIONS, "-show_packets", "-show_entries", "packet=pos,size,pts,dts,duration",
                "-of", "csv=p=0", pcm]
        lines = [f"{pos//4},{pos//4},4096,16384,{pos}\n" for pos in range(0, size, 16384)]
        expected = "".join(lines).encode()
        for arm, exe in programs.items():
            if output([exe, *args]) != expected:
                raise ValueError(f"{arm}: incorrect packet projection at {size} input bytes")
        qualified.append({"pcm_bytes": size, "packet_rows": len(lines), "qualified_output_bytes": len(expected)})
    measured = bench.measure(programs, work, rounds) if rounds else []
    return {"qualified": qualified, "throughput": measured, "stream_delivery_and_rss": resources}


def amr(products, sources, work, rounds, iterations):
    source = module("historical_amr_media", sources / "amr-format/ports/ffmpeg/amr/check.py")
    source.fixtures(work)
    arms = {name: products / "amr-format" / name / ("stock" if name == "stock" else "vive")
            for name in ("stock", "external", "embedded")}
    rows, qualification = [], []
    for wide, band in enumerate(("nb", "wb")):
        for name in (band + ".amr", band + "-raw.auto"):
            path = work / name
            args = ["-v", "error", "-show_error", "-show_format", "-show_streams", "-show_packets",
                    "-show_data", "-of", "json", "-i", path]
            commands = {arm: [directory / "ffprobe", *args] for arm, directory in arms.items()}
            expected = output(commands["stock"])
            result = json.loads(expected)
            sizes = source.SIZES[wide]
            observed = [int(packet["size"]) for packet in result["packets"]]
            if observed != [sizes[i % len(sizes)] for i in range(116)] or result["streams"][0]["sample_rate"] != str((8000, 16000)[wide]):
                raise ValueError(f"stock {name}: incorrect authored packet sequence")
            qualification.append(process_case("probe-" + name, commands, expected, 116, "AMR frame", 0, work))
        path = work / (band + ".amr")
        count_args = ["-v", "error", "-count_packets", "-show_entries", "stream=codec_name,sample_rate,nb_read_packets",
                      "-of", "json", "-i", path]
        commands = {arm: [directory / "ffprobe", *count_args] for arm, directory in arms.items()}
        expected = output(commands["stock"])
        stream = json.loads(expected)["streams"][0]
        if (stream["codec_name"], stream["nb_read_packets"], stream["sample_rate"]) != (
                "amr_" + band, "116", str((8000, 16000)[wide])):
            raise ValueError(f"{band}: counted stream differs from the original observation")
        rows.append(process_case("ffprobe-" + band, commands, expected, 116, "AMR frame", rounds, work))
        args = ["-hide_banner", "-v", "error", "-nostdin", "-i", path, "-map", "0:a:0", "-c:a", "copy",
                "-f", "amr", "pipe:1"]
        commands = {arm: [directory / "ffmpeg", *args] for arm, directory in arms.items()}
        qualification.append(process_case("copy-" + band, commands, path.read_bytes(), 116, "AMR frame", 0, work))
    callbacks = module("registered_amr_callbacks", HERE / "amr.py")
    return {"qualified": qualification, "cases": rows, "registered_probes": callbacks.probes(products, work, iterations, rounds)}


def main():
    common = Path(subprocess.check_output(["git", "-C", ROOT, "rev-parse", "--path-format=absolute",
                                          "--git-common-dir"], text=True).strip()).parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=("probe-stream", "caf-variants", "amr-format", "amr-parser"))
    parser.add_argument("--cache", type=Path, default=os.getenv("VIVE_FFMPEG_FORMAT_PRODUCTS", common / ".research-cache/ffmpeg"))
    parser.add_argument("--sources", type=Path, help="source folder produced by format_history/prepare.py stage")
    parser.add_argument("--media", type=Path, help="optional local FATE amrnb/4.75k.amr file for the CAF frame writer")
    parser.add_argument("--rounds", type=int, default=6, help="paired blocks; zero qualifies without a timing cohort")
    parser.add_argument("--iterations", type=int, default=128, help="repetitions of each bounded registered API workload")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.rounds < 0 or args.iterations < 1 or (args.profile == "probe-stream" and args.rounds == 1):
        parser.error("use nonnegative rounds, at least one CAF iteration, and at least two FFprobe timing blocks")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cache = args.cache.resolve()
    sources = (args.sources or cache / "format-sources").resolve()
    products = cache / "historical"
    with tempfile.TemporaryDirectory(prefix="vive-format-history-") as folder:
        work = Path(folder)
        if args.profile == "probe-stream":
            data = probe(products, sources, work, args.rounds)
        elif args.profile == "amr-format":
            data = amr(products, sources, work, args.rounds, args.iterations)
        elif args.profile == "amr-parser":
            client = module("registered_amr_callbacks", HERE / "amr.py")
            data = client.parser(products, sources, work, args.iterations, args.rounds)
        else:
            caf = module("registered_caf_history", HERE / "caf.py")
            data = caf.replay(products / "caf-variants", sources, work, args.rounds, args.iterations, args.media)
    data.update(profile=args.profile, source_revision=(sources / args.profile / "revision").read_text().strip(),
                rounds=args.rounds, cpu_affinity=sorted(os.sched_getaffinity(0)))
    receipt = products / args.profile / "build.json"
    if receipt.is_file():
        data["products"] = json.loads(receipt.read_text())
    if args.profile in ("amr-format", "amr-parser"):
        data["first_products"] = json.loads((products / (args.profile + "-first") / "build.json").read_text())
    encoded = json.dumps(data, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
