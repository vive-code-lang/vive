"""Observe the original registered AVBufferPool calls and their returned values."""
import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(HERE.parent)]
from original import balances, fixtures
from replay import table

EVIDENCE = HERE.parent / "evidence/buffer_pool"
CLIENTS = ("small_video", "small_audio", "large_video", "large_audio", "api", "frame")
FIELDS = ("calls", "success", "nonzero", "one")
COLUMNS = ("calls", "successful", "last_output_nonzero", "last_output_one")


def observe(args, work):
    from products import build
    product = build(args)
    if args.stage_only:
        return {"source_tree": str(product)}
    if not args.inherit_affinity:
        cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
    roles = args.registration or ["standalone", "combined"]
    clients = args.client or (CLIENTS if args.full else ("small_video", "api"))
    original = {}
    with gzip.open(EVIDENCE / "resource-counts.tsv.gz", "rt") as rows:
        for row in csv.DictReader(rows, delimiter="\t"):
            original[row["registration"], row["client"], row["symbol"]] = dict(zip(FIELDS, (int(row[k]) for k in COLUMNS)))
    client_output = json.loads((HERE / "original-clients.json").read_text())["stock_client_stdout"]
    films = {}
    for size, frames, samples in (("small", 19, 8191), ("large", 769, 1048583)):
        if any(client.startswith(size + "_") for client in clients):
            for kind, fixture in fixtures(work / size, frames, samples).items():
                films[size + "_" + kind] = fixture
    result = {"products": json.loads((product / "products.json").read_text()), "runs": [], "rows": [],
              "compared_fields": 0, "matching_fields": 0, "cpu_affinity": sorted(os.sched_getaffinity(0))}
    for role in roles:
        programs = product / role
        for client in clients:
            argv, expected = ([programs / client], client_output[client].encode()) if client not in films else (
                [programs / "ffmpeg", *films[client][0], "pipe:1"], films[client][1])
            child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            output, trace = child.communicate()
            if child.returncode or output != expected:
                raise RuntimeError((role, client, child.returncode, trace.decode()[-1000:]))
            counters = {}
            for line in trace.decode().splitlines():
                tag, name, *values = line.split()
                if tag != "LEAF" or len(values) != len(FIELDS):
                    raise ValueError(line)
                counters[name] = dict(zip(FIELDS, map(int, values)))
            if set(counters) != set(result["products"]["trace_symbols"]):
                raise ValueError((role, client, "incomplete symbol trace"))
            result["runs"].append({"registration": role, "client": client, "pid": child.pid,
                "argv": list(map(str, argv)), "output_bytes": len(output), "balances": balances(counters),
                "output_verified": True, "client_output": output.decode() if client not in films else None})
            (work / (role + "-" + client + ".stderr")).write_bytes(trace)
            for symbol, fresh in counters.items():
                saved = original[role, client, symbol]
                result["rows"].append({"registration": role, "client": client, "symbol": symbol,
                    "original": saved, "fresh": fresh})
                result["compared_fields"] += len(FIELDS)
                result["matching_fields"] += sum(fresh[k] == saved[k] for k in FIELDS)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true", help="regrade the original counters and timing tables")
    parser.add_argument("--details", action="store_true", help="include per-series historical clock medians")
    parser.add_argument("--full", action="store_true", help="run all six original clients")
    affinity = parser.add_mutually_exclusive_group()
    affinity.add_argument("--cpu", type=int, help="pin the clients to this CPU (default: first allowed CPU)")
    affinity.add_argument("--inherit-affinity", action="store_true", help="measure cache reuse under the current CPU set")
    parser.add_argument("--client", action="append", choices=CLIENTS)
    parser.add_argument("--registration", action="append", choices=("standalone", "combined"))
    parser.add_argument("--compiler", choices=("historical", "before", "after"), default="historical")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/avutil-pool-callbacks")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--stock-build", type=Path)
    parser.add_argument("--native-c", type=Path)
    parser.add_argument("--cc", default="gcc")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
    if args.history or args.details:
        result = {"recorded_tables": [table(f, args.details) for f in sorted(EVIDENCE.rglob("*.tsv.gz"))]}
    else:
        if sys.platform != "linux" and not args.stage_only:
            parser.error("the original clients require Linux pthreads and GNU linker wrapping")
        if args.artifacts:
            result = observe(args, args.artifacts)
        else:
            with tempfile.TemporaryDirectory() as temporary:
                result = observe(args, Path(temporary))
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    if args.artifacts:
        (args.artifacts / "report.json").write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
