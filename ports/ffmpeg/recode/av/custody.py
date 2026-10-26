"""Check packet movement, independently drained clocks and cancellation in a diagnostic build."""
import argparse
from collections import Counter
import errno
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import CASES, command
from recode.parallel_check import TRACE
from recode.parallel_trace import check_workers
from remux.check import packets, probe, same

MUX = re.compile(r"\[[av]ost#0:(\d+)/(?:copy|mpeg4)[^\]]*\] muxer <- pts:(-?\d+) pts_time:\S+ "
                 r"dts:(-?\d+) dts_time:\S+ duration:(\d+) duration_time:\S+ size:(\d+)")


def inspect(log, mode, clocks):
    active, acquired, reads = set(), Counter(), set()
    roles = {"decode": {}, "encode": {}}
    cell = None
    puts, moves, writes, mux = Counter(), Counter(), [], []
    phases, queue, write_events = [], [], []
    audio_head = None
    for line in log.splitlines():
        r = line.split()
        if not r:
            continue
        if r[0] in ("VIVE_ENCODE", "VIVE_TRANSCODE") and r[1] in ("acquire", "release"):
            key = (r[2], r[3])
            if r[1] == "acquire":
                assert key not in active, line
                active.add(key)
                acquired[r[2]] += 1
            else:
                active.remove(key)
        elif r[:2] == ["VIVE_RECODE_PACKET", "read"]:
            reads.add((r[3], int(r[5]), int(r[7])))
        elif r[:2] == ["VIVE_PARALLEL", "worker"]:
            _, _, op, role, tid, ok = r
            assert op not in roles[role]
            roles[role][op] = (int(tid), int(ok))
        elif r[0] == "VIVE_PARALLEL" and r[1] in ("audio", "queue"):
            kind, op = r[1:3]
            queue.append(op)
            if kind == "audio":
                item = (r[3], int(r[4]), int(r[5]))
                assert item in reads, line
            else:
                item = tuple(r[3:])
            if op == "put":
                assert cell is None and "cancel" not in queue, line
                cell = (kind, item)
                puts[kind] += 1
            elif op in ("get", "drop"):
                assert cell == (kind, item), line
                cell = None
                moves[kind, op] += 1
                if kind == "audio" and op == "get":
                    assert audio_head is None
                    audio_head = item
            elif op == "full":
                assert cell is not None, line
        elif r[0] == "VIVE_AV_MUX":
            stream, pts, dts, duration, size = map(int, r[1:6])
            mux.append([stream, pts, dts, duration, size])
            if stream == 1:
                assert audio_head == (r[6], pts, size), line
                audio_head = None
        elif r[:2] == ["VIVE_ENCODE", "phase"]:
            phases.append(r[2])
        elif r[:2] == ["VIVE_ENCODE", "write"]:
            writes.append(r[2])
            write_events.append((r[3], int(r[4])))
        elif r[:3] == ["VIVE_ENCODE", "reject", "write"]:
            writes.append("reject " + r[-1])
            write_events.append((r[3], int(r[4])))
    assert cell is None and audio_head is None and not active
    same("ten released acquisitions", acquired,
         Counter(input=1, decoder=1, encoder=1, output=1, frame=3, packet=3))
    same("header and trailer attempts", phases, ["header", "trailer"])
    check_workers(roles, mode == "complete")
    for stream in (0, 1):
        submitted = [row for row in mux if row[0] == stream]
        expected = [row for row in clocks if row[0] == stream]
        same("submitted packet clocks", submitted,
             expected if mode == "complete" else expected[:len(submitted)])
    if mode == "complete":
        assert writes == ["ok"] * len(clocks) and queue.count("cancel") == 0
        assert "VIVE_TRANSCODE read eof " in log and "VIVE_ENCODE flush ok " in log
    else:
        same("one sticky cancellation", queue.count("cancel"), 1)
        if mode == "cancel-full":
            assert queue.index("full") < queue.index("cancel") and moves["audio", "drop"] == 1
            assert "refused" in queue and not writes
        else:
            same("third write refusal", writes, ["ok", "ok", "reject 3", "error"])
            h = write_events[2][0]
            same("same packet shell and EINVAL", write_events, [(h, 0), (h, 0), (h, 3), (h, -errno.EINVAL)])
            same("three submitted packets", len(mux), 3)
            assert "VIVE_ENCODE flush " not in log
    return {"put": dict(puts), "get": {k: moves[k, "get"] for k in puts},
            "drop": {k: moves[k, "drop"] for k in puts}, "writes": writes,
            "cancel": queue.count("cancel"), "decoder_joined": "join" in roles["decode"],
            "decoder_succeeded": bool(roles["decode"]["join"][1]),
            "acquired_and_released": dict(acquired), "submitted": mux}


def packet_contents(observation, stream):
    return [{k: v for k, v in p.items() if k != "pos"} for p in packets(observation, stream)]


def run(stock, app, corpus, work):
    work.mkdir(parents=True, exist_ok=True)
    results = {}
    for name in CASES:
        source = corpus / (name + "-input.mkv")
        argv = command(stock, source, work / (name + "-stock.mkv"))
        argv[1:3] = ["-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts"]
        ref = subprocess.run(argv, capture_output=True, check=True, timeout=20)
        (work / (name + "-stock.log")).write_bytes(ref.stderr)
        clocks = [list(map(int, row)) for row in MUX.findall(ref.stderr.decode())]
        assert {row[0] for row in clocks} == {0, 1}
        results[name] = {}
        for mode, env in (("complete", {}), ("cancel-full", {"VIVE_PARALLEL_CANCEL_FULL": "1"}),
                          ("write3", {"VIVE_ENCODE_FAIL": "write:3"})):
            prefix = name + "-" + mode
            result = subprocess.run(command(app, source, work / (prefix + ".mkv")),
                                    env={**os.environ, **TRACE, **env}, capture_output=True, timeout=20)
            (work / (prefix + ".log")).write_bytes(result.stderr)
            same("command exit", result.returncode, int(mode != "complete"))
            results[name][mode] = inspect(result.stderr.decode(), mode, clocks)
            if mode == "write3":
                accepted = results[name][mode]["submitted"][:2]
                for nofill in (False, True):
                    ffprobe = stock.with_name("ffprobe")
                    actual = probe(ffprobe, work / (prefix + ".mkv"), nofill=nofill)
                    full = probe(ffprobe, work / (name + "-stock.mkv"), nofill=nofill)
                    for stream in (0, 1):
                        n = sum(row[0] == stream for row in accepted)
                        same("persisted packets preceding refusal", packet_contents(actual, stream),
                             packet_contents(full, stream)[:n])
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock-build", "app", "corpus", "work"):
        p.add_argument("--" + arg, type=Path, required=True)
    a = p.parse_args()
    results = run(a.stock_build / "ffmpeg", a.app, a.corpus, a.work)
    (a.work / "custody.json").write_text(json.dumps(results, indent=2) + "\n")
    print("three complete, three blocked-sender cancellations and three third-write refusals")
