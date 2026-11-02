"""Replay public Matroska packet drains, FIFO delivery and registered frame buffers."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import resource
from statistics import median
import subprocess
import tarfile
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXTURES = {"laces": ("ordinary", "xiph", "fixed", "ebml", "max256"),
            "fifo": ("mixed-file", "mixed-pipe", "ebml"),
            "frames": ("mixed-file", "ebml", "stripped", "wavpack")}
PROVIDERS = {"laces": ("laces",), "fifo": ("fifo", "fifo-copy", "fifo-poll", "fifo-both"), "frames": ("fifo", "frames")}
QUEUE_FIELDS = ("packets", "pushes", "pops", "empty_polls", "cleared", "peak", "remaining")


def output(command, data=None):
    result = subprocess.run([str(x) for x in command], input=data, capture_output=True)
    if result.returncode:
        raise ValueError(f"{command} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def compare(actual, expected, label):
    if actual != expected:
        if isinstance(actual, bytes) and isinstance(expected, bytes):
            index = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                         min(len(actual), len(expected)))
            raise ValueError(f"{label} differs at byte {index}, lengths {len(actual)} and {len(expected)}")
        raise ValueError(f"{label}: observed {actual!r}, expected {expected!r}")


def observe(products, case, name, path, info, piped):
    source, data = ("pipe:0", path.read_bytes()) if piped else (path, None)
    label = f"{products.name}/{name}/{'pipe' if piped else 'file'}"
    raw = output([products / "drain", "dump", source], data)
    lines = raw.splitlines()
    compare(lines[-1], lines[0].replace(b"packet ", b"held ", 1), label + " first packet held after EOF/close")
    packets = [line.split() for line in lines[:-1]]
    streams = info["streams"]
    count = sum(s["packets"] for s in streams)
    compare(Counter(int(p[1]) for p in packets), {i: s["packets"] for i, s in enumerate(streams)}, label + " counts")
    compare(sum(int(p[7]) for p in packets), info["payload_bytes"], label + " bytes")
    result = {"dump": raw}
    summary = {"packets": count, "payload_bytes": info["payload_bytes"], "input_bytes": info["input_bytes"],
               "stream_packets": [s["packets"] for s in streams],
               "side_data_elements": sum(int(p[8]) for p in packets)}
    queue = {}
    for limit in (0, 1):
        numbers = map(int, output([products / "queue", source, limit], data).split())
        queue[str(limit)] = dict(zip(QUEUE_FIELDS, numbers, strict=True))
        compare(queue[str(limit)]["packets"], limit or count, label + " queue deliveries")
        if case != "laces":
            held = output([products / "hold", source, limit], data)
            before, after = held.split(b"closed\n")
            reads, *retained = before.splitlines()
            compare(reads, f"read {limit or count}".encode(), label + " lifetime deliveries")
            compare(retained, after.splitlines(), label + " retained packets")
            result[f"held_{limit}"] = held
    summary["queue"] = queue
    if name in ("ebml", "xiph", "stripped", "max256"):
        peak = 256 if name == "max256" else 4
        compare(queue["0"]["peak"], peak, label + " full-drain high water")
        compare(queue["1"]["cleared"], peak - 1, label + " queued packets released on early close")
    if case != "frames":
        return result, summary

    buffers = output([products / "buffers", source], data)
    rows = [line.split() for line in buffers.splitlines()]
    held_count = sum(row[0] == b"closed" for row in rows)
    compare(held_count, len(streams), label + " stream buffers after close")
    shared, adopted = [0] * len(streams), [0] * len(streams)
    for row in rows:
        if row[0] == b"packet":
            stream, _, offset, span, size, same = map(int, row[1:])
            codec = streams[stream]["codec"]
            shared[stream] += same
            if codec == "wavpack" or (name == "stripped" and codec == "flac"):
                compare((offset, span, same), (0, size + 64, 0), label + " adopted and padded frame")
                adopted[stream] += 1
    result["buffers"] = buffers
    summary.update(shared_previous_by_stream=shared, padded_adoptions_by_stream=adopted, buffers_after_close=held_count)
    frames = output([products / "ffprobe", "-v", "error", "-threads", "1", "-show_frames",
                     "-show_entries", "frame=stream_index,media_type,pts,pkt_dts,nb_samples,width,height",
                     "-of", "json", source], data)
    result["frames"] = frames
    decoded = json.loads(frames)["frames"]
    summary["decoded_frames_by_stream"] = [sum(frame.get("stream_index") == i for frame in decoded)
                                            for i in range(len(streams))]
    summary["decoded_samples_by_stream"] = [sum(int(frame.get("nb_samples", 0)) for frame in decoded
                                               if frame.get("stream_index") == i) for i in range(len(streams))]
    summary["decoded_bytes_by_stream"] = []
    for i, stream in enumerate(streams):
        if "oracle" not in stream:
            summary["decoded_bytes_by_stream"].append(None)
            continue
        decoded_bytes = output([products / "ffmpeg", "-v", "error", "-threads", "1", "-i", source,
                                    "-map", f"0:{i}", "-threads", "1", "-c", stream["encoder"],
                                    "-f", stream["format"], "pipe:1"], data)
        compare(decoded_bytes, (path.parent / stream["oracle"]).read_bytes(), label + f" decoded stream {i}")
        summary["decoded_bytes_by_stream"].append(len(decoded_bytes))
        if stream["format"] == "s16le":
            compare(2 * summary["decoded_samples_by_stream"][i], len(decoded_bytes), label + " PCM samples")
    return result, summary


def qualify(arms, case, work, manifest, fixtures):
    results = {}
    for name in fixtures:
        by_transport = {}
        for piped in (False, True):
            reference = None
            for arm, product in arms.items():
                outputs, summary = observe(product, case, name, work / (name + ".mkv"), manifest[name], piped)
                if arm == "stock":
                    reference = outputs, summary
                else:
                    for key, data in outputs.items():
                        compare(data, reference[0][key], f"{arm}/{name}/{key}")
                    compare(summary, reference[1], f"{arm}/{name} counters")
            by_transport["pipe" if piped else "file"] = reference[1]
        results[name] = by_transport
    return results


def sibling(cpu):
    if cpu is None:
        return None
    values = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    siblings = []
    for entry in values.split(","):
        first, _, last = entry.partition("-")
        siblings.extend(range(int(first), int(last or first) + 1))
    return next((x for x in siblings if x != cpu), None)


def ticks(cpu):
    if cpu is None:
        return None
    line = next(line for line in Path("/proc/stat").read_text().splitlines() if line.startswith(f"cpu{cpu} "))
    fields = list(map(int, line.split()[1:9]))
    total = sum(fields)
    return total - fields[3] - fields[4], total


def measure(arms, source, info, rounds, laps, smt, idle):
    count = sum(s["packets"] for s in info["streams"])
    names = list(arms)
    groups, retained = [], []
    for i in range(rounds * (10 if idle else 1)):
        schedule = names if i // len(names) % 2 == 0 else names[::-1]
        pos = i % len(names)
        order = schedule[pos:] + schedule[:pos]
        initial = ticks(smt)
        samples = {}
        for arm in order:
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = perf_counter_ns()
            fields = output([arms[arm] / "drain", "bench", source, laps]).split()
            elapsed = perf_counter_ns() - start
            end = resource.getrusage(resource.RUSAGE_CHILDREN)
            packets, size, cpu, wall = map(int, fields)
            compare((packets, size), (count * laps, info["payload_bytes"] * laps), str(source) + "/" + arm)
            samples[arm] = {"packets": packets, "payload_bytes": size, "drain_thread_cpu_ns": cpu, "drain_wall_ns": wall,
                            "process_wall_ns": elapsed,
                            "process_child_cpu_ns": round((end.ru_utime + end.ru_stime - usage.ru_utime - usage.ru_stime) * 1e9)}
        final = ticks(smt)
        busy, total = (final[0] - initial[0], final[1] - initial[1]) if initial is not None else (None, None)
        keep = not idle or (busy == 0 and total > 0)
        group = {"order": order, "sibling_busy_ticks": busy, "sibling_total_ticks": total, "retained": keep, "arms": samples}
        groups.append(group)
        if keep:
            retained.append(samples)
        if len(retained) == rounds:
            break
    if len(retained) != rounds:
        raise ValueError(f"only {len(retained)} idle-sibling groups for {source} after {len(groups)} attempts")

    def ratios(left, right):
        return median(group[left]["drain_thread_cpu_ns"] / group[right]["drain_thread_cpu_ns"] for group in retained)
    summary = {arm: {"median_drain_cpu_ns_per_packet": median(g[arm]["drain_thread_cpu_ns"] / (count * laps) for g in retained),
                     "median_drain_wall_ns_per_packet": median(g[arm]["drain_wall_ns"] / (count * laps) for g in retained),
                     "paired_cpu_ratio_to_stock": ratios(arm, "stock")} for arm in arms}
    return {"packets_per_drain": count, "groups": groups, "summary": summary,
            "paired_frame_over_fifo_cpu": {arm[:-7]: ratios(arm, arm[:-7] + "-fifo") for arm in arms
                                          if arm.endswith("-frames") and arm[:-7] + "-fifo" in arms},
            "paired_after_before_cpu": {arm[6:]: ratios(arm, "before-" + arm[6:]) for arm in arms
                                        if arm.startswith("after-") and "before-" + arm[6:] in arms}}


def run(args, work):
    with tarfile.open(HERE / "fixtures.tar.xz") as archive:
        archive.extractall(work, filter="data")
    manifest = json.loads((work / "manifest.json").read_text())["fixtures"]
    cache = args.cache.resolve()
    build_path = cache / "build.json"
    if not build_path.is_file():
        raise SystemExit(f"Prepare the Matroska products with {HERE / 'prepare.py'} --cache {cache} and a pinned FFmpeg build.")
    build = json.loads(build_path.read_text())
    fixtures = args.fixture or FIXTURES[args.case]
    if any(name not in FIXTURES[args.case] for name in fixtures):
        raise ValueError(f"{args.case} accepts fixtures {FIXTURES[args.case]}")
    arms = {"stock": cache / "stock"}
    for core in build["core_revisions"]:
        for profile in PROVIDERS[args.case]:
            name = core + "-" + profile
            arms[name] = cache / name
    smt = sibling(args.cpu)
    if args.idle_sibling and smt is None:
        raise ValueError("--idle-sibling needs --cpu with a visible SMT sibling")
    cpu_model = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                      if line.startswith("model name")), platform.machine())
    report = {"case": args.case, "machine": platform.machine(), "system": platform.system(), "kernel": platform.release(),
              "cpu_model": cpu_model, "python": platform.python_version(), "cpu": args.cpu,
              "sibling": smt, "idle_sibling_required": args.idle_sibling, "laps": args.laps, "rounds": args.rounds,
              "arms": list(arms), "build": build, "qualified": qualify(arms, args.case, work, manifest, fixtures)}
    if not args.check_only:
        report["timings"] = {name: measure(arms, work / (name + ".mkv"), manifest[name],
                                           args.rounds, args.laps, smt, args.idle_sibling) for name in fixtures}
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("case", choices=FIXTURES)
    base = Path(os.environ.get("VIVE_FFMPEG_CACHE", ROOT / ".research-cache/ffmpeg"))
    p.add_argument("--cache", type=Path, default=base / "historical/matroska-delivery")
    p.add_argument("--fixture", action="append", help="run only the named media shape; repeat to select several")
    p.add_argument("--rounds", type=int, default=3, help="alternating sample groups")
    p.add_argument("--laps", type=int, default=32, help="complete drains in one native timing sample")
    p.add_argument("--cpu", type=int, help="pin all child processes to this logical Linux CPU")
    p.add_argument("--idle-sibling", action="store_true", help="retain groups with an accounted, idle SMT sibling")
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--artifacts", type=Path, help="retain extracted fixtures and report in this directory")
    p.add_argument("--output", type=Path, help="write the report here instead of stdout")
    args = p.parse_args()
    if args.rounds < 1 or args.laps < 1:
        p.error("--rounds and --laps must be positive")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-matroska-") as temp:
        work = args.artifacts or Path(temp)
        work.mkdir(parents=True, exist_ok=True)
        report = run(args, work)
        encoded = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (work / "report.json").write_text(encoded)
        if args.output:
            args.output.write_text(encoded)
        else:
            print(encoded, end="")


if __name__ == "__main__":
    main()
