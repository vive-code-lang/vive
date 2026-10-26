"""Verify the saved timing, gate receipts and container evidence without running media."""
from collections import Counter
import csv
from datetime import datetime
import json
from math import isclose
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
COMMON = HERE.parents[2] / "hflip/9e5bd7e/linux/summary.py"


def read(path):
    return json.loads((HERE / path).read_text())


def table(path):
    with (HERE / path).open(newline="") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def receipts(path):
    return [json.loads(line) for line in (HERE / path).read_text().splitlines()]


def verify_timing(rows, commands):
    children = receipts("runs.jsonl")
    warmup, measured = children[:6], children[6:]
    assert len(rows) == len(measured) == 144
    assert Counter((c["case"], c["arm"]) for c in warmup) == Counter(
        (case, arm) for case in commands for arm in ("stock", "vive"))
    assert all(c["phase"] == "warmup" for c in warmup)
    assert all(c["returncode"] == 0 and c["stderr"] == "" for c in children)
    utc = lambda value: datetime.fromisoformat(value)
    interval = read("interval.json")
    assert utc(warmup[-1]["finished_utc"]) <= utc(interval["started_utc"])
    assert utc(interval["started_utc"]) <= utc(measured[0]["started_utc"])
    assert utc(measured[-1]["finished_utc"]) <= utc(interval["finished_utc"])
    for a, b in zip(children, children[1:]):
        assert utc(a["started_utc"]) <= utc(a["finished_utc"]) <= utc(b["started_utc"])
    for row, child in zip(rows, measured, strict=True):
        assert child["phase"] == "measured"
        assert all(str(child[k]) == row[k] for k in ("arm", "case", "wall_ns", "user_ns", "system_ns"))

    # Both Linux studies used the same seed, cases, pair schedule and TSV layout.
    calculated = runpy.run_path(str(COMMON))["summarize"](rows)
    report = read("summary.json")["workloads"]
    for case, desc in calculated.items():
        recorded = report[case]
        assert recorded["arm_order_counts"] == {"stock,vive": 12, "vive,stock": 12}
        for stat, src in (("wall", "wall"), ("cpu", "child_cpu")):
            actual = desc[stat]["paired_vive_stock"]
            official = recorded["paired_vive_over_stock"][src]
            for k, v in zip(("q25", "median", "q75"), (official["iqr"][0], official["median"], official["iqr"][1])):
                assert isclose(actual[k], v, rel_tol=1e-14)
            assert desc[stat]["lower_blocks"] == official["below_one"]
            for arm in ("stock", "vive"):
                assert isclose(desc[stat][arm + "_ms"]["median"], recorded["median_ms"][arm][stat], rel_tol=1e-14)


def verify_admission(commands):
    sources = read("admission/stock.json")["workloads"]
    traces = table("admission/premux.tsv")
    assert len(traces) == 2 * 258
    assert sum(c["expected_pictures"] for c in sources.values()) == 177
    assert sum(c["samples"] for c in sources.values()) == 322008
    timing_start = read("interval.json")["started_utc"]
    for role in ("public", "diagnostic", "diagnostic-trace"):
        result = read("admission/" + role + ".json")
        calls = receipts("admission/" + role + "-commands.jsonl")
        assert result["passed"] and result["finished_utc"] < timing_start
        assert len(calls) == 57 and all(c["returncode"] == 0 for c in calls)
        for case, fact in sources.items():
            item = result["workloads"][case]
            assert (item["pictures"], item["pcm_samples"]) == (fact["expected_pictures"], fact["samples"])
            cmd = commands[case]
            assert cmd["stock"][:3] == cmd["vive"][:3] == ["taskset", "-c", "76,78"]
            assert cmd["stock"][4:] == cmd["vive"][4:]
            candidate = result["candidate"]
            assert sum(c["argv"] == [candidate, *cmd["vive"][4:]] for c in calls) == 1
            if role == "diagnostic-trace":
                assert item["premux_checked"]
    for case, ref in sources.items():
        observed = [r for r in traces if r["case"] == case]
        for stream, source_rows in enumerate((ref["stock_video_premux_pts_dts_duration_size"],
                                              [t[1:] for t in ref["stock_pcm_premux_index_pts_dts_duration_size"]])):
            for arm in ("stock", "vive"):
                recorded = [[int(r[k]) for k in ("pts", "dts", "duration", "size")] for r in observed
                            if r["arm"] == arm and int(r["stream"]) == stream]
                assert recorded == source_rows


def verify_container():
    observations = read("container/duration.json")["rows"]
    probes = {(r["case"], r["arm"]): r for r in read("container/probe.json")}
    stock = read("admission/stock.json")["workloads"]
    public = read("admission/public.json")["workloads"]
    for r in observations:
        data = bytes.fromhex(r["info_element_hex"])
        assert data[:4] == bytes.fromhex("1549a966") and data[4] & 127 == len(data) - 5 == r["info_payload_bytes"]
        # In these captures the element IDs are 1–3 bytes and sizes are short.
        # Walk actual child boundaries so a byte sequence inside a name is not mistaken for an element.
        i, elements = 5, {}
        while i < len(data):
            prefix = data[i]
            width = 1 if prefix & 128 else 2 if prefix & 64 else 3
            tag = int.from_bytes(data[i:i+width], "big")
            size = data[i+width]
            assert size & 128
            i += width + 1
            elements[tag] = data[i:i+(size & 127)]
            i += size & 127
        assert i == len(data) and int.from_bytes(elements[0x2AD7B1], "big") == 1000000
        probe = probes[r["case"], r["arm"]]
        physical_duration = json.loads(probe["stdout"])["format"].get("duration")
        assert probe["returncode"] == 0 and not probe["stderr"]
        if r["arm"] == "stock":
            ticks, = struct.unpack(">d", elements[0x4489])
            assert ticks == r["duration_ticks"] and float(physical_duration) == ticks / 1000
            assert stock[r["case"]]["output_file_bytes"] == r["file_bytes"]
        else:
            assert 0x4489 not in elements and physical_duration is None and r["duration_ticks"] is None
            assert r["file_bytes"] == public[r["case"]]["candidate_output_bytes"]
            assert stock[r["case"]]["output_file_bytes"] - r["file_bytes"] == 11


if __name__ == "__main__":
    commands = read("commands.json")
    verify_timing(table("rows.tsv"), commands)
    verify_admission(commands)
    verify_container()
    print("Verified 144 timed children, 72 pairs, six warmups, 258 pre-mux tuples, and six container headers.")
