#!/usr/bin/env python3
"""Qualify and time the registered FFmpeg H.264 CABAC provider comparisons."""
import argparse
import itertools
import json
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent
STUDY = json.loads((HERE / "study.json").read_text())


def cli_args(path):
    return ["-nostdin", "-hide_banner", "-loglevel", "error", "-xerror", "-err_detect", "explode",
            "-threads", "1", "-filter_threads", "1", "-i", str(path), "-map", "0:v:0", "-threads", "1",
            "-c:v", "rawvideo", "-f", "rawvideo"]


def parse_observation(raw):
    counts = {"providers": {}, "syntax": {}, "skip_outcomes": {}}
    for line in raw.decode().splitlines():
        tag, key, value = line.split()
        if tag == "CABAC_PROVIDER":
            counts["providers"][key] = int(value)
        elif tag == "CABAC_SYNTAX":
            counts["syntax"][STUDY["syntax"][int(key)]] = int(value)
        elif tag == "CABAC_SKIP":
            counts["skip_outcomes"][["coded", "skipped", "skipped_slice_end"][int(key)]] = int(value)
        else:
            raise ValueError(f"Unexpected FFmpeg diagnostic: {line}")
    return counts


def preloaded(program, path, repeats):
    p = subprocess.run([program, "decode", path, str(repeats)], capture_output=True, check=True)
    elapsed, frames, luma = map(int, p.stdout.split())
    return elapsed, frames, luma, p.stderr


def check_hits(arm, sample, counts, full_process):
    p = counts["providers"]
    syntax = p["vive_h264_cabac_syntax"]
    if sum(counts["syntax"].values()) != syntax or bool(syntax) != (sample != "baseline"):
        raise ValueError(f"{arm}/{sample} has unexpected CABAC syntax counts: {counts}")
    if not full_process:
        return
    reference = STUDY["samples"][sample]
    if arm in ("quad", "skip", "before-unification", "after-unification"):
        groups = p["vive_h264_cabac_quad"]
        if "quad_groups" in reference and groups != reference["quad_groups"]:
            raise ValueError(f"{arm}/{sample} produced {groups} groups, expected {reference['quad_groups']}")
        if sample == "720p-first6" and not groups:
            raise ValueError("The 720p prefix did not execute the four-block residual provider")
    if arm in ("skip", "before-unification", "after-unification"):
        actual = list(counts["skip_outcomes"].values())
        if sum(actual) != p["vive_h264_cabac_skip_end"]:
            raise ValueError(f"Skip provider outcomes differ from calls: {actual}")
        if "skip_outcomes" in reference and actual != reference["skip_outcomes"]:
            raise ValueError(f"{sample} has skip outcomes {actual}, expected {reference['skip_outcomes']}")
        if sample == "720p-first6" and not all(actual[:2]):
            raise ValueError(f"Missing coded or skipped macroblocks on the 720p prefix: {actual}")
    if arm == "refs" and sample in ("ref-short", "ref-long", "mbaff-samples-tff"):
        if not p["vive_h264_cabac_refs"] or not p["vive_h264_ref_default"]:
            raise ValueError(f"{sample} did not exercise checked reference parsing and planning")
        if sample == "mbaff-samples-tff" and not p["vive_h264_ref_mbaff"]:
            raise ValueError("The interlaced stream did not exercise the MBAFF reference view")


def qualify(programs, sample, arms, packed):
    path = HERE / "samples" / (sample + ".h264")
    metadata = STUDY["samples"][sample]
    args = [*cli_args(path), "pipe:1"]
    stock = subprocess.run([programs["stock"]["ffmpeg"], *args], capture_output=True, check=True)
    if stock.stderr or len(stock.stdout) != metadata["raw_bytes"]:
        raise ValueError(f"{sample}: stock emitted {len(stock.stdout)} bytes, expected {metadata['raw_bytes']}")
    receipts = {}
    for arm in arms:
        tools = programs[arm]
        entry = {}
        if arm != "stock":
            for executable in ("ffmpeg", "ffmpeg-observed"):
                checked = subprocess.run([tools[executable], *args], capture_output=True, check=True)
                if checked.stdout != stock.stdout:
                    raise ValueError(f"{arm}/{sample}/{executable}: decoded pixels differ from stock")
                if executable == "ffmpeg-observed":
                    entry["process"] = parse_observation(checked.stderr)
                    check_hits(arm, sample, entry["process"], True)
                elif checked.stderr:
                    raise ValueError(checked.stderr.decode())
        if arm in packed:
            _, frames, luma, err = preloaded(tools["preloaded"], path, 0)
            if err or frames != metadata["frames"]:
                raise ValueError(f"{arm}/{sample}: preloaded client decoded {frames} frames")
            entry["luma_per_decode"] = luma
            if arm != "stock":
                # Subtract demux/probe and the client's one untimed warm decode.
                observers = [parse_observation(preloaded(tools["preloaded-observed"], path, n)[3]) for n in (0, 1)]
                base, one = observers
                entry["preloaded"] = {kind: {k: v - base[kind][k] for k, v in values.items()}
                                      for kind, values in one.items()}
                check_hits(arm, sample, entry["preloaded"], False)
        receipts[arm] = entry
    if len({receipts[arm]["luma_per_decode"] for arm in packed}) > 1:
        raise ValueError(f"{sample}: checked and stock preloaded clients disagree on decoded luma")
    if "after-unification" in receipts and receipts["after-unification"]["process"] != receipts["before-unification"]["process"]:
        raise ValueError(f"{sample}: pre- and post-unification builds exercised different CABAC provider calls")
    for arm in (arm for arm in arms if arm.startswith("native-")):
        switched = {s["syntax"] for s in STUDY["syntax_families"][arm.removeprefix("native-")]}
        original = receipts["quad"]["process"]["syntax"]
        expected = {kind: 0 if kind in switched else count for kind, count in original.items()}
        if receipts[arm]["process"]["syntax"] != expected or not any(original[k] for k in switched):
            raise ValueError(f"{sample}/{arm}: native syntax dispatch did not match the selected family")
    return receipts


def complete_decode(program, path):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    p = subprocess.run([program, *cli_args(path), "-y", os.devnull],
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
    elapsed = time.monotonic_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if p.stderr:
        raise ValueError(p.stderr.decode())
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return {"wall_ns": elapsed, "child_cpu_ns": round(cpu * 1e9)}


def orders(arms):
    if len(arms) == 3:
        return list(itertools.permutations(arms))
    n = len(arms)
    offsets = [(j + 1) // 2 if j % 2 else -j // 2 for j in range(n)]
    rotated = [[arms[(i + j) % n] for j in offsets] for i in range(n)]
    return rotated + [order[::-1] for order in rotated] if n % 2 else rotated


def sibling_ticks(cpu):
    topology = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    siblings = set()
    for span in topology.split(","):
        ends = list(map(int, span.split("-")))
        siblings.update(range(ends[0], ends[-1] + 1))
    siblings.discard(cpu)
    return {int(fields[0][3:]): list(map(int, fields[1:9])) for line in Path("/proc/stat").read_text().splitlines()
            if (fields := line.split()) and fields[0] in {f"cpu{s}" for s in siblings}}


def measure(study, sample, programs, qualified, rounds, target_ms):
    path = HERE / "samples" / (sample + ".h264")
    metadata = STUDY["samples"][sample]
    arms = study["arms"]
    interval = study["interval"]
    repeats = 1
    if interval == "preloaded":
        pilots = [preloaded(programs["stock"]["preloaded"], path, 1)[0] for _ in range(2)]
        repeats = max(1, round(target_ms * 1e6 / statistics.median(pilots)))

    def trial(arm):
        if interval == "process":
            return complete_decode(programs[arm]["ffmpeg"], path)
        elapsed, frames, luma, err = preloaded(programs[arm]["preloaded"], path, repeats)
        if err or frames != repeats * metadata["frames"] or luma != repeats * qualified[arm]["luma_per_decode"]:
            raise ValueError(f"{arm}/{sample}: timed preloaded client lost frames or changed luma")
        return {"wall_ns": elapsed}

    for arm in arms:
        trial(arm)
    groups = [{"order": order, "arms": {arm: trial(arm) for arm in order}}
              for order in orders(arms) * rounds]
    summaries = {}
    for arm in arms:
        times = [g["arms"][arm] for g in groups]
        summary = {key: statistics.median(row[key] for row in times) for key in times[0]}
        decodes_per_second = repeats * 1e9 / summary["wall_ns"]
        summary["frames_per_second"] = metadata["frames"] * decodes_per_second
        summary["paired_wall_over_stock"] = statistics.median(g["arms"][arm]["wall_ns"] /
                                                               g["arms"]["stock"]["wall_ns"] for g in groups)
        if "reference" in study:
            summary["paired_wall_over_checked_reference"] = statistics.median(
                g["arms"][arm]["wall_ns"] / g["arms"][study["reference"]]["wall_ns"] for g in groups)
        if arm != "stock":
            counts = qualified[arm][interval]
            summary["syntax_calls_per_second"] = {k: v * decodes_per_second for k, v in counts["syntax"].items() if v}
            summary["provider_calls_per_second"] = {k: v * decodes_per_second for k, v in counts["providers"].items() if v}
        summaries[arm] = summary
    result = {"interval": interval, "repeats": repeats, "groups": groups, "summary": summaries}
    if "reference" not in study:
        result["paired_candidate_over_previous"] = statistics.median(
            g["arms"][arms[-1]]["wall_ns"] / g["arms"][arms[-2]]["wall_ns"] for g in groups)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path("/tmp/vive-ffmpeg-cabac"))
    p.add_argument("--output", type=Path)
    p.add_argument("--study", choices=STUDY["studies"], nargs="+",
                   default=[name for name in STUDY["studies"] if name != "unification"])
    p.add_argument("--case", choices=STUDY["samples"], nargs="+", default=list(STUDY["samples"]))
    p.add_argument("--cpu", type=int)
    p.add_argument("--rounds", type=int, default=1, help="complete balanced rotations per input")
    p.add_argument("--target-ms", type=float, default=20, help="stock pilot target for the preloaded interval")
    p.add_argument("--qualify-only", action="store_true")
    a = p.parse_args()
    if a.rounds < 1 or a.target_ms <= 0:
        p.error("rounds and target-ms must be positive")
    cpu = a.cpu if a.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    selected = [(name, spec, sample) for name in a.study for spec in [STUDY["studies"][name]]
                for sample in spec["samples"] if sample in a.case]
    if not selected:
        p.error("the selected studies do not use these inputs")
    arms = sorted({arm for _, spec, _ in selected for arm in spec["arms"]})
    build = {arm: json.loads((a.cache / "products" / arm / "registered.json").read_text()) for arm in arms}
    programs = {arm: row["programs"] for arm, row in build.items()}
    start = time.monotonic()
    model = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                  if line.startswith("model name")), platform.machine())
    results = {"cpu": cpu, "cpu_model": model, "platform": platform.platform(),
               "builds": {arm: {k: v for k, v in row.items() if k != "programs"} for arm, row in build.items()},
               "qualifications": {}, "studies": {}}
    for sample in sorted({s for _, _, s in selected}):
        matching = [spec for _, spec, s in selected if s == sample]
        using = sorted({arm for spec in matching for arm in spec["arms"]})
        packed = {arm for spec in matching if spec["interval"] == "preloaded" for arm in spec["arms"]}
        qualified = qualify(programs, sample, using, packed)
        results["qualifications"][sample] = {"frames": STUDY["samples"][sample]["frames"],
                                             "complete_raw_bytes": STUDY["samples"][sample]["raw_bytes"],
                                             "arms": qualified}
    results["qualify_s"] = time.monotonic() - start
    if not a.qualify_only:
        ticks = sibling_ticks(cpu)
        for name, spec, sample in selected:
            qualified = results["qualifications"][sample]["arms"]
            row = measure(spec, sample, programs, qualified, a.rounds, a.target_ms)
            results["studies"].setdefault(name, {})[sample] = row
        final = sibling_ticks(cpu)
        results["sibling_ticks"] = {s: [b - a for a, b in zip(ticks[s], final[s])] for s in ticks}
    results["elapsed_s"] = time.monotonic() - start
    output = a.output or a.cache / "results.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(results, indent=2) + "\n")
    print(f"{len(results['qualifications'])} streams, {len(selected)} comparisons, {len(arms)} products, "
          f"{results['elapsed_s']:.3f} s: {output}")


if __name__ == "__main__":
    main()
