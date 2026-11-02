"""Qualify complete decoded frames and predictor events, then time resident H.264 decoding."""
import argparse
import base64
from contextlib import nullcontext
from datetime import datetime, timezone
import gzip
import json
import math
import os
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.ffmpeg.h264_intra.prepare import HERE, ROOT, STUDY, normalize, options, products
from benchmarks.studies.ffmpeg.h264_intra.clock import measure, schedule, summarize
from benchmarks.studies.ffmpeg.h264_intra.dispatch import compare as compare_dispatch
from h264_idct_blocks_check import with_depth
from h264_idct_check import decode


def history(count):
    stage = STUDY["stages"][str(count)]
    report = json.loads((ROOT / stage["timing"]).read_text())
    arms = ["stock", "vive", *(["previous"] if stage["previous"] else [])]
    rows = report["rows"]
    observed = [(r["pair"], r["stream"], tuple(r["order"])) for r in rows]
    if observed != list(schedule(stage["full_cases"], arms, report["pairs"])):
        raise ValueError("The captured case or arm order differs from the original experiment")
    if summarize(rows, stage["full_cases"], arms) != report["summary"]:
        raise ValueError("The captured samples do not reproduce the published FPS, ratios and inclusive IQRs")
    for row in rows:
        if row["frames"] != STUDY["inputs"][row["stream"]]["frames"] * report["repeats"]:
            raise ValueError(f"The original frame denominator changed in {row['stream']}")
    return report


def expected_trace(tapes, count, name):
    direct = tapes[str(count)].get(name)
    if direct is not None:
        return base64.b64decode(direct), "original"
    # Each extension records its new operation with a distinct shape tag.
    tags = {7: {16}, 19: {4,16}, 30: {4,16,40,48}, 42: {4,8,16,40,48}}
    for n in (19,30,42,52):
        if n > count and name in tapes[str(n)]:
            full = base64.b64decode(tapes[str(n)][name])
            return (b"".join(full[i:i+3] for i in range(0, len(full), 3) if full[i+1] in tags[count]),
                    f"projected from the original {n}-callback trace")
    raise ValueError(f"No ordered trace for {name} with {count} callbacks")


def films(names, work):
    streams = {}
    for name in names:
        record = STUDY["inputs"][name]
        path = ROOT / record["path"]
        if "sps_depth" in record:
            generated = work / (name + ".h264")
            generated.write_bytes(with_depth(path.read_bytes(), record["sps_depth"], input_depth=9))
            path = generated
        streams[name] = path
    return streams


def qualify(count, prepared, streams, work, tapes, keep):
    stage = STUDY["stages"][str(count)]
    records = {}
    for name, path in streams.items():
        source = STUDY["inputs"][name]
        stock = decode(prepared["stock"] / "ffmpeg", path, source["format"])
        if len(stock) != source["raw_bytes"]:
            raise ValueError(f"Unexpected stock frame byte count for {name}")
        if keep:
            (work / (name + ".rawvideo")).write_bytes(stock)
        observed = {"stock": {"decoded_bytes": len(stock)}}
        for arm, product in prepared.items():
            if arm == "stock":
                continue
            n = stage["previous"] if arm == "previous" else count
            trace = work / f"{name}-{arm}.records"
            trace.write_bytes(b"")
            checked = decode(product / "ffmpeg", path, source["format"])
            if arm == "portable":
                if checked != stock:
                    raise ValueError(f"Portable predictor pixels changed for {name}")
                observed[arm] = {"decoded_bytes": len(checked), "provider": "upstream portable C"}
                continue
            traced = decode(product / "trace-ffmpeg", path, source["format"],
                            os.environ | {"VIVE_H264_PRED_TRACE": str(trace)})
            if stock != checked or stock != traced:
                raise ValueError(f"Complete decoded pixels changed for {name} with {arm}")
            events = trace.read_bytes()
            expected, origin = expected_trace(tapes, n, name)
            if expected != events:
                raise ValueError(f"Original ordered predictor events changed for {name} with {arm}")
            observed[arm] = {"decoded_bytes":len(checked), "trace_bytes":len(events),
                             "callbacks":len(events) // STUDY["stages"][str(n)]["event_bytes"], "trace_reference":origin}
        records[name] = observed
    return records


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--history-only", action="store_true")
    p.add_argument("--full", action="store_true", help="original five- or seven-stream, twelve-round, twelve-playback schedule")
    p.add_argument("--all-streams", action="store_true", help="compare the entire original trace and pixel corpus")
    p.add_argument("--case", action="append", help="select an original timed stream")
    p.add_argument("--pairs", type=int)
    p.add_argument("--repeats", type=int)
    p.add_argument("--seed", type=int, default=264)
    p.add_argument("--cpu", type=int)
    p.add_argument("--artifacts", type=Path, help="keep full stock pixels and checked callback event streams")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    stage = STUDY["stages"][str(args.stage)]
    historical = history(args.stage)
    result = {"stage_callbacks":args.stage, "comparison":args.comparison,
              "historical_intervals":sum(len(r["ns"]) for r in historical["rows"])}
    if args.history_only:
        result["historical"] = historical["summary"]
    else:
        normalize(args)
        prepared = products(args, args.stage)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        names = args.case or (stage["full_cases"] if args.full else [stage["default_case"]])
        if not set(names) <= set(stage["full_cases"]):
            p.error("--case must select one of " + ", ".join(stage["full_cases"]))
        full_inputs = stage["all_streams"] if args.all_streams else names
        with gzip.open(HERE / "original-traces.json.gz", "rt") as stream:
            traces = json.load(stream)
        with (nullcontext(args.artifacts.resolve()) if args.artifacts else TemporaryDirectory(prefix="vive-h264-intra-")) as temp:
            work = Path(temp)
            work.mkdir(parents=True, exist_ok=True)
            streams = films(full_inputs, work)
            result["qualification"] = qualify(args.stage, prepared, streams, work, traces, bool(args.artifacts))
            clients = {arm:folder/"resident" for arm,folder in prepared.items()}
            pairs = (historical["pairs"] if args.full else math.factorial(len(clients))) if args.pairs is None else args.pairs
            repeats = (historical["repeats"] if args.full else 1) if args.repeats is None else args.repeats
            if repeats < 1:
                p.error("--repeats must be positive")
            if args.comparison in ("portable", "instructions"):
                result["dispatch"] = compare_dispatch(*(prepared[arm] / "dispatch" for arm in ("stock","after","portable")))
            original_samples = {r["stream"]:r["sample"] // historical["repeats"] for r in historical["rows"]}
            selected = {n:streams[n] for n in names}
            if args.comparison == "instructions":
                from benchmarks.studies.ffmpeg.h264_intra.profile import profiles
                originals = {n:(STUDY["inputs"][n]["frames"], original_samples[n]) for n in names}
                result["instructions"] = profiles(prepared, selected, work, originals, stage["exports"])
            else:
                start = perf_counter_ns()
                rows = measure(clients, selected, pairs, repeats, args.seed)
                wall_ns = perf_counter_ns() - start
                for row in rows:
                    name = row["stream"]
                    if row["frames"] != repeats * STUDY["inputs"][name]["frames"] or row["sample"] != repeats * original_samples[name]:
                        raise ValueError(f"The original resident frame count or pixel observation changed for {name}")
                candidate = {"original": "vive", "specialize": "specialized"}.get(args.comparison, "after")
                result.update(pairs=pairs,repeats=repeats,seed=args.seed,rows=rows,cohort_wall_ns=wall_ns,
                              summary=summarize(rows,names,clients,candidate))
            result.update(arms={a:json.loads((v/"build.json").read_text()) for a,v in prepared.items()},
                          cpu=args.cpu,finished_utc=datetime.now(timezone.utc).isoformat())
    if args.output:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(json.dumps(result,indent=2)+"\n")
        print(json.dumps({"output":str(args.output),"stage_callbacks":args.stage,
                          "intervals":sum(len(r["ns"])for r in result.get("rows",[])),
                          "instruction_profiles":sum(len(v) for v in result.get("instructions",{}).get("rows",{}).values())}))
    else:
        print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
