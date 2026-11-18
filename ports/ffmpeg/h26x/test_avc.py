"""Run the pinned FFmpeg AVC FATE catalog and compare damaged streams on two builds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from upstream.fate.run import catalog, launch, outcomes, snapshots
from h26x.avc_cabac.damage_check import damaged, primed_client

THREAD_MODES = ((1, "frame+slice"), (3, "frame"), (3, "slice"))


def run_fate(build, out, samples, jobs):
    out.mkdir(exist_ok=True, parents=True)
    command = ["make", "-f", "Makefile", "-f", str(PORT / "upstream/fate/catalog.mak"),
               "GEN=no", "IGNORE_TESTS=", "REPORT=standard"]
    available = catalog(command, build, out / "catalog.log", samples)["software"]
    names = {name for name in available if "h264" in name.lower() or "-avc-" in name.lower()}
    if not any(name.startswith("fate-h264-conformance-") for name in names):
        raise ValueError(f"{build} has no upstream H.264 conformance tests configured")
    result = {}
    for threads, thread_type in THREAD_MODES:
        lane = out / f"{threads}-{thread_type}"
        lane.mkdir(exist_ok=True)
        before = snapshots(build / "tests/data/fate")
        status = launch([*command, f"-j{jobs}", "-k", "V=1", f"THREADS={threads}",
                         "THREAD_TYPE=" + thread_type, "SAMPLES=" + str(samples), *sorted(names)],
                        build, lane / "make.log")
        cases, refs, errors = outcomes(build, lane, names, before, {"avc": names}, samples)
        result[lane.name] = {"make_exit": status, "cases": {k: v[1] for k, v in sorted(cases.items())},
                             "missing_references": refs, "make_errors": errors}
        (lane / "verdicts.json").write_text(json.dumps(result[lane.name], indent=2) + "\n")
        failures = {k: v for k, v in result[lane.name]["cases"].items() if v != "pass"}
        print(f"{build.name} {lane.name}: {len(names) - len(failures)}/{len(names)} FATE passed, "
              f"make exit {status}", flush=True)
    return result


def damaged_trace(client, sample, policy, seed):
    # The public client emits native int64 records and tightly packed planes.
    # Retain each record and its pixel digest without storing decoded video.
    trace = []
    with subprocess.Popen([client, str(seed), sample, policy], stdout=subprocess.PIPE) as process:
        while (tag := process.stdout.read(8)):
            kind = struct.unpack("=q", tag)[0]
            words = 10 if kind == 2 else 2
            fields = struct.unpack(f"={words}q", process.stdout.read(words * 8))
            entry = [kind, *fields]
            if kind == 2:
                entry.append(hashlib.sha256(process.stdout.read(fields[-1])).hexdigest())
            trace.append(entry)
        return process.wait(), trace


def damaged_streams(builds, out, samples):
    probes = {mode: primed_client(build / "ffmpeg") for mode, build in builds.items()}
    cases = {name: samples / "h264" / name for name in (
        "er-filter-bframes.h264", "er-list1-fallback.h264", "data_partitioning_ab.h264",
        "h264refframeregression.mp4")}
    # Cut inside an actual coded picture, preserving the stream's SPS/PPS and CABAC setup.
    stream = (samples / "h264-conformance/CABREF3_Sand_D.264").read_bytes()
    cut = out / "truncated-cabac.264"
    cut.write_bytes(stream[:len(stream) // 2])
    cases[cut.name] = cut
    # A damaged 4:2:2 macroblock can exhaust the nominal CABAC padding while its
    # packet still owns readable RBSP bytes used to finish the slice.
    fixture = PORT / "h264_pred_streams/lossless-422-x264-164.h264"
    last_cut = out / "truncated-lossless-422.h264"
    last_cut.write_bytes(next(data for case, data in damaged(fixture.read_bytes())
                             if case == (7, "truncated")))
    cases[last_cut.name] = last_cut
    results = []
    for name, sample in cases.items():
        for policy in ("ignore_err", "explode"):
            for seed in (0, 165):
                outputs = []
                for mode, probe in probes.items():
                    code, trace = damaged_trace(probe, sample, policy, seed)
                    lane = out / "damage" / mode
                    lane.mkdir(parents=True, exist_ok=True)
                    (lane / f"{name}-{policy}-{seed}.json").write_text(json.dumps(trace) + "\n")
                    outputs.append((code, trace))
                results.append({"sample": name, "error_policy": policy, "initial_fill": seed,
                                "exit": [code for code, _ in outputs],
                                "frames": [sum(record[0] == 2 for record in trace) for _, trace in outputs],
                                "identical": outputs[0] == outputs[1] and outputs[0][0] == 0})
    (out / "damaged.json").write_text(json.dumps(results, indent=2) + "\n")
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", required=True, type=Path, help="qualify_avc stock/vive build root")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--samples", required=True, type=Path)
    p.add_argument("-j", type=int, required=True, help="make jobs per build")
    p.add_argument("--mode", choices=("both", "stock", "vive"), default="both")
    args = p.parse_args()
    out, samples = args.out.resolve(), args.samples.resolve()
    out.mkdir(exist_ok=True, parents=True)
    modes = ("stock", "vive") if args.mode == "both" else (args.mode,)
    builds = {mode: args.build.resolve() / mode for mode in modes}
    with ThreadPoolExecutor() as pool:
        tasks = {mode: pool.submit(run_fate, build, out / mode, samples, args.j) for mode, build in builds.items()}
        damage = damaged_streams(builds, out, samples) if len(builds) == 2 else []
        verdicts = {mode: task.result() for mode, task in tasks.items()}
    if len(builds) == 2:
        for lane in verdicts["stock"]:
            if verdicts["stock"][lane]["cases"].keys() != verdicts["vive"][lane]["cases"].keys():
                raise ValueError(f"{lane}: H.264 FATE catalogs differ")
    return int(any(lane["make_exit"] or any(v != "pass" for v in lane["cases"].values())
                   for build in verdicts.values() for lane in build.values()) or
               any(not d["identical"] for d in damage))


if __name__ == "__main__":
    raise SystemExit(main())
