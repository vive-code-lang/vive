"""Replay exact retained two-stream inputs against a supplied candidate; no timing."""
import argparse
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HELPER = Path(__file__).resolve().parents[2] / "bench.py"
spec = importlib.util.spec_from_file_location("retained_av_bench", HELPER)
bench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--stock", type=Path, required=True)
parser.add_argument("--candidate", type=Path, required=True)
parser.add_argument("--revision", required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--trace", action="store_true")
parser.add_argument("--fixtures", type=Path, required=True)
parser.add_argument("--reference", type=Path, required=True)
args = parser.parse_args()
args.output.mkdir(parents=True, exist_ok=False)
reference = json.loads(args.reference.read_text())
env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_", "ASAN_", "UBSAN_"))}
if args.trace:
    env.update(dict.fromkeys(("VIVE_PARALLEL_TRACE", "VIVE_RECODE_TRACE", "VIVE_ENCODE_TRACE", "VIVE_TRANSCODE_TRACE"), "1"))
original_run = subprocess.run
receipt = (args.output / "commands.jsonl").open("w", buffering=1)

def utc():
    return datetime.now(timezone.utc).isoformat()

def traced_run(argv, *positional, **kwargs):
    row = {"argv": [os.fspath(a) for a in argv], "cwd": os.fspath(kwargs.get("cwd", Path.cwd())),
           "started_utc": utc()}
    try:
        result = original_run(argv, *positional, **kwargs)
        row.update(returncode=result.returncode, finished_utc=utc())
        receipt.write(json.dumps(row) + "\n")
        return result
    except BaseException as exc:
        row.update(error=repr(exc), finished_utc=utc())
        receipt.write(json.dumps(row) + "\n")
        raise

subprocess.run = traced_run
started = utc()
report = {"candidate_revision": args.revision, "candidate": str(args.candidate.resolve()),
          "stock": str(args.stock.resolve()), "helper": str(HELPER), "started_utc": started,
          "retained_stock_gate": str(args.reference), "workloads": {}}
for name, expected in reference["workloads"].items():
    source = args.fixtures / (name + "-input.mkv")
    saved_stock = args.fixtures / (name + "-stock.mkv")
    current_source, source_data = bench.inspect(args.stock, source)
    bench.same(name + " retained input facts", current_source, expected["input"])
    stock_facts, stock_data = bench.inspect(args.stock, saved_stock)
    bench.same(name + " retained stock facts", stock_facts, expected["stock"])
    dest = args.output / (name + "-candidate.mkv")
    with dest.open("wb") as out:
        result = subprocess.run(bench.command(args.candidate, source, "-"),
                                stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.PIPE, env=env)
    (args.output / (name + "-candidate.stderr")).write_bytes(result.stderr)
    bench.same(name + " candidate exit", result.returncode, 0)
    actual, data = bench.inspect(args.stock, dest)
    bench.same(name + " reopened media, interleaved clocks, and display", actual, stock_facts)
    for kind in ("video", "audio"):
        bench.same(name + " complete compressed " + kind + " packets", data[kind], stock_data[kind])
    bench.same(name + " copied authored PCM", data["audio"], source_data["audio"])
    bench.same(name + " decoded YUV", bench.planes(args.stock, dest), bench.planes(args.stock, saved_stock))
    bench.same(name + " decoded authored PCM", bench.decoded(args.stock, dest, "a", ""), source_data["audio"])
    if args.trace:
        actual_mux = [list(map(int, line.split()[1:6])) for line in result.stderr.decode().splitlines()
                      if line.startswith("VIVE_AV_MUX ")]
        expected_mux = [[0, *row] for row in expected["stock_video_premux_pts_dts_duration_size"]]
        expected_mux += expected["stock_pcm_premux_index_pts_dts_duration_size"]
        for stream in (0, 1):
            bench.same(name + " stream pre-mux clocks and extents",
                       [row for row in actual_mux if row[0] == stream],
                       [row for row in expected_mux if row[0] == stream])
    report["workloads"][name] = {"passed": True, "pictures": expected["expected_pictures"],
        "pcm_samples": expected["samples"], "input_audio_index": expected["input_audio_index"],
        "candidate_output_bytes": dest.stat().st_size, "premux_checked": args.trace}
    print(name, "passed", flush=True)
report.update(finished_utc=utc(), passed=True)
(args.output / "gate.json").write_text(json.dumps(report, indent=2) + "\n")
receipt.close()
