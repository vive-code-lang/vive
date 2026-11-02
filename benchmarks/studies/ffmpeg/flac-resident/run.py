#!/usr/bin/env python3
"""Replay the warmed FLAC encoder and LPC analysis on four original texture profiles."""
import argparse
from collections import defaultdict
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import struct
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
STUDY = json.loads((HERE / "study.json").read_text())
SHAPES = [(ch, n) for ch in STUDY["inputs"]["channels"] for n in STUDY["inputs"]["frame_samples"]]
METRICS = ("nanoseconds", "cpu_cycles", "calls", "samples", "output_units", "sampled_sum")


def texture(channels, block):
    rng = random.Random(STUDY["inputs"]["texture_seed"])
    values = []
    for i in range(8 * block):
        for channel in range(channels):
            value = (i * 87) % 27000 - 13500 + (i * 493) % 10000 - 5000
            value += (channel + 1) * ((i * 103) % 2400 - 1200) + rng.randrange(-16, 17)
            values.append(value)
    return struct.pack("<" + "h" * len(values), *values)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect_planes(data, block):
    rows = []
    offset = 0
    while offset < len(data):
        count, minimum, maximum, precision = struct.unpack_from("=4I", data, offset)
        assert count == block and minimum <= maximum
        rows.append((minimum, maximum, precision))
        offset += 16 + 4 * count
    assert offset == len(data)
    return rows


def inspect_coefficients(data, planes):
    offset = 0
    for minimum, maximum, _ in planes:
        order, shift = struct.unpack_from("=2i", data, offset)
        assert minimum <= order <= maximum and 0 <= shift <= 15
        offset += 4 * (2 + order)
    assert offset == len(data)


def invoke(command, env=None):
    result = subprocess.run(command, env={**os.environ, **(env or {})}, capture_output=True, check=True)
    fields = list(map(int, result.stdout.split()))
    assert len(fields) == len(METRICS)
    return dict(zip(METRICS, fields)), result.stderr.decode()


def command(products, arm, scope, raw, planes, channels, block, passes, out):
    if scope == "lpc":
        return [products / arm / "lpc", planes, str(passes), out]
    return [products / arm / scope, raw, str(channels), "44100", str(block), str(passes), out, "16"]


def qualify(products, arm_names, scratch, channels, block):
    label = f"{channels}-{block}"
    work = scratch / label
    work.mkdir(parents=True, exist_ok=True)
    raw, planes = work / "input.s16le", work / "captured.planes"
    pcm = texture(channels, block)
    raw.write_bytes(pcm)
    planes.write_bytes(b"")
    invoke(command(products, "stock", "capture", raw, planes, channels, block, 1, work / "capture.flac"),
           {"VIVE_FLAC_LPC_CAPTURE": str(planes)})
    plane_bytes = planes.read_bytes()
    descriptors = inspect_planes(plane_bytes, block)
    assert len(descriptors) == 8 * channels
    warm = {"VIVE_FLAC_ENCODE_PROFILE": "1"}
    reference_packet = reference_words = None
    observations = {}
    for arm in arm_names:
        target, words = work / (arm + ".flac"), work / (arm + ".words")
        full, _ = invoke(command(products, arm, "registered", raw, planes, channels, block, 1, target), warm)
        coefficient, _ = invoke(command(products, arm, "lpc", raw, planes, channels, block, 1, words))
        packet_data, word_data = target.read_bytes(), words.read_bytes()
        assert (full["calls"], full["samples"]) == (8, 8 * block)
        assert (coefficient["calls"], coefficient["samples"]) == (len(descriptors), len(descriptors) * block)
        inspect_coefficients(word_data, descriptors)
        if arm == "stock":
            reference_packet, reference_words = packet_data, word_data
            decoder = products / "stock/stock/ffmpeg"
            decoded = subprocess.check_output([decoder, "-v", "error", "-xerror", "-f", "flac", "-i", target,
                                               "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"])
            assert decoded == pcm + pcm
            hits = None
        else:
            assert packet_data == reference_packet and word_data == reference_words, (label, arm)
            observed = work / (arm + "-observed.flac")
            _, output = invoke(command(products, arm, "observed", raw, planes, channels, block, 1, observed), warm)
            assert observed.read_bytes() == reference_packet
            line, = [s for s in output.splitlines() if s.startswith("flac-providers ")]
            order, window, avx2, correlation = map(int, line.split()[1:])
            if arm == "order":
                assert order == 2 * len(descriptors) and window == avx2 == correlation == 0
            else:
                assert window + avx2 == correlation == 2 * len(descriptors), (label, arm, line)
            hits = dict(order=order, scalar_window=window, avx2_window=avx2, autocorrelation=correlation)
        observations[arm] = dict(provider_calls_in_warm_and_measured_pass=hits,
                                 measured_packets=full["calls"], measured_lpc_calls=coefficient["calls"])
    info = {"channels":channels, "frame_samples":block, "sample_rate_hz":44100, "pcm_bytes":len(pcm),
            "pcm_sha256":digest(pcm), "captured_planes":len(descriptors), "captured_bytes":len(plane_bytes),
            "captured_sha256":digest(plane_bytes), "warm_plus_measured_frames":16,
            "encoded_bytes":len(reference_packet), "encoded_sha256":digest(reference_packet),
            "coefficient_words":len(reference_words)//4, "coefficient_sha256":digest(reference_words),
            "complete_packet_and_coefficient_equality":True, "decoded_complete_pcm":True, "providers":observations}
    return raw, planes, info


def summary(rows, arms):
    by_case = defaultdict(list)
    for row in rows:
        by_case[(row["study"],row["scope"],row["channels"],row["frame_samples"])].append(row)
    result = []
    for (study,scope,ch,block), records in by_case.items():
        stock, previous, checked = arms[study]
        def ratios(a, b):
            values = [r["arms"][a]["nanoseconds"] / r["arms"][b]["nanoseconds"] for r in records]
            return [round(q,6) for q in statistics.quantiles(values,n=4,method="inclusive")]
        medians = {a:round(statistics.median(r["arms"][a]["nanoseconds"]/r["arms"][a]["calls"]
                                             for r in records),2) for a in arms[study]}
        result.append({"study":study,"scope":scope,"channels":ch,"frame_samples":block,
                       "passes":records[0]["passes"],"calls_per_trial":records[0]["arms"][stock]["calls"],
                       "samples_per_trial":records[0]["arms"][stock]["samples"],"median_ns_per_call":medians,
                       "paired_q25_median_q75":{previous+"_over_"+stock:ratios(previous,stock),
                                                 checked+"_over_"+stock:ratios(checked,stock),
                                                 checked+"_over_"+previous:ratios(checked,previous)}})
    return sorted(result,key=lambda row:(row["study"],row["scope"],row["channels"],row["frame_samples"]))


def execute(a, scratch):
    chosen = list(STUDY["studies"]) if a.study=="all" else [a.study]
    arms = {s:STUDY["studies"][s]["arms"] for s in chosen}
    all_arms = list(dict.fromkeys(n for names in arms.values() for n in names))
    receipts = {n:json.loads((a.products/n/"receipt.json").read_text()) for n in all_arms}
    shapes = [shape for shape in SHAPES if not a.shape or f"{shape[0]}x{shape[1]}" in a.shape]
    scopes = ("registered", "lpc") if a.scope == "both" else (a.scope,)
    inputs = {shape: qualify(a.products, all_arms, scratch, *shape) for shape in shapes}
    rng = random.Random(a.seed)
    orders = {}
    for s in chosen:
        for scope in scopes:
            for shape in shapes:
                order = list(itertools.permutations(arms[s])) * (a.rounds//6)
                rng.shuffle(order)
                orders[s,scope,*shape] = order
    rows=[]
    begin=time.monotonic()
    for round_id in range(a.rounds):
        cases=list(orders)
        rng.shuffle(cases)
        for study,scope,channels,block in cases:
            order=orders[study,scope,channels,block][round_id]
            raw,planes,info=inputs[channels,block]
            original=STUDY["original_passes"][scope][f"{channels}-{block}"]
            passes=original if a.original_counts else a.passes or (original+63)//64
            values={}
            for n in order:
                values[n],_=invoke(command(a.products,n,scope,raw,planes,channels,block,passes,"-"),
                                   {"VIVE_FLAC_ENCODE_PROFILE":"1"})
            expected=passes*(8 if scope=="registered" else info["captured_planes"])
            assert all((x["calls"],x["samples"])==(expected,expected*block) for x in values.values())
            assert len({(x["output_units"],x["sampled_sum"]) for x in values.values()})==1
            rows.append(dict(study=study,scope=scope,channels=channels,frame_samples=block,
                             round=round_id,passes=passes,order=order,arms=values))
    elapsed=time.monotonic()-begin
    report={"ffmpeg":receipts["stock"]["ffmpeg"],"receiver":STUDY["receiver"],"host":platform.platform(),
            "cpu_model":next(s.split(":",1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                             if s.startswith("model name")), "pinned_cpu":a.cpu,"rounds":a.rounds,"seed":a.seed,
            "passes":"original per-case counts" if a.original_counts else a.passes or "original per-case counts divided by 64, rounded up",
            "method":"One whole eight-frame warm pass and fixed measured passes per resident process. All six arm orders occur equally. Each elapsed timer is inside its native client. Capture, I/O, setup, flush and independent validation are outside the timers.",
            "receipts":receipts,"qualification":[v[2] for v in inputs.values()],
            "matched_groups":len(rows),"timed_processes":len(rows)*3,"timing_loop_seconds":round(elapsed,3),
            "summary":summary(rows,arms)}
    return report,rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = REPO / ".research-cache/benchmarks/flac-resident/products"
    parser.add_argument("--products", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_FLAC_RESIDENT_PRODUCTS", default)))
    parser.add_argument("--study", choices=[*STUDY["studies"], "all"], default="all")
    parser.add_argument("--shape", choices=[f"{ch}x{size}" for ch, size in SHAPES], action="append",
                        help="limit the replay to a channel count and frame size; repeat to select more")
    parser.add_argument("--scope", choices=["registered", "lpc", "both"], default="both")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--rounds", type=int, default=6, help="complete six-permutation blocks")
    counts = parser.add_mutually_exclusive_group()
    counts.add_argument("--passes", type=int, help="override the default historical counts divided by 64")
    counts.add_argument("--original-counts", action="store_true", help="use historical per-case and per-scope pass counts")
    parser.add_argument("--seed", type=int, default=20261027)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--groups", type=Path, help="write one matched triple per JSONL row")
    parser.add_argument("--artifacts", type=Path, help="keep PCM, captured planes, full FLAC and coefficients")
    args = parser.parse_args()
    if args.rounds < 6 or args.rounds % 6 or (args.passes is not None and args.passes < 1):
        parser.error("Use a positive pass count and a multiple of six rounds.")
    if platform.system() != "Linux":
        parser.error("This registered AVCodec/LPC replay runs on Linux.")
    args.products = args.products.resolve()
    if not (args.products / "stock/receipt.json").exists():
        parser.error("Run the FLAC resident prepare.py first, then pass --products.")
    allowed = os.sched_getaffinity(0)
    if args.cpu is None:
        args.cpu = min(allowed)
    if args.cpu not in allowed:
        parser.error("The selected CPU is outside this process's affinity.")
    os.sched_setaffinity(0, {args.cpu})
    start = time.monotonic()
    if args.artifacts:
        report, rows = execute(args, args.artifacts.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="vive-flac-resident-") as scratch:
            report, rows = execute(args, Path(scratch))
    report["wall_seconds"] = round(time.monotonic() - start, 3)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    if args.groups:
        args.groups.parent.mkdir(parents=True, exist_ok=True)
        args.groups.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows))
    for row in report["summary"]:
        last = list(row["paired_q25_median_q75"])[-1]
        print(f"{row['study']:11} {row['scope']:10} {row['channels']}x{row['frame_samples']:4} "
              f"{last} {row['paired_q25_median_q75'][last][1]:.3f}x")
    print(f"{report['matched_groups']} matched triples, {report['timed_processes']} timed processes, "
          f"{report['wall_seconds']:.2f} s")


if __name__ == "__main__":
    main()
