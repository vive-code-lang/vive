"""Verify corrected Linux measurements and saved stdout gates without running a media process."""
from collections import Counter
import csv
from datetime import datetime
import json
from math import isclose
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
REC = HERE.parents[2]
STOCK_CONTROL = REC / "av/b9d23b1/linux/admission/stock.json"


def json_file(path):
    return json.loads(path.read_bytes())


def json_lines(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def tsv(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def verify_timing():
    rows = tsv(HERE / "rows.tsv")
    receipts = json_lines(HERE / "runs.jsonl")
    warmups = [r for r in receipts if r["phase"] == "warmup"]
    measured = [r for r in receipts if r["phase"] == "measured"]
    argv = json_file(HERE / "commands.json")
    assert len(receipts) == 150 and len(rows) == len(measured) == 144 and receipts == warmups + measured
    assert Counter((r["case"], r["arm"]) for r in warmups) == Counter((case, arm) for case in argv for arm in ("stock", "vive"))
    assert all(r["returncode"] == 0 and r["stderr"] == "" for r in receipts)
    dt = datetime.fromisoformat
    interval = json_file(HERE / "interval.json")
    assert dt(warmups[-1]["finished_utc"]) <= dt(interval["started_utc"]) <= dt(measured[0]["started_utc"])
    assert dt(measured[-1]["finished_utc"]) <= dt(interval["finished_utc"])
    for first, second in zip(receipts, receipts[1:]):
        assert dt(first["started_utc"]) <= dt(first["finished_utc"]) <= dt(second["started_utc"])
    for row, receipt in zip(rows, measured, strict=True):
        assert all(row[k] == str(receipt[k]) for k in ("case", "arm", "wall_ns", "user_ns", "system_ns"))
    expected = json_file(HERE / "summary.json")["workloads"]
    calc = runpy.run_path(str(REC / "hflip/9e5bd7e/linux/summary.py"))["summarize"](rows)
    for case in calc:
        assert expected[case]["arm_order_counts"] == {"stock,vive": 12, "vive,stock": 12}
        for key, stat in (("wall", "wall"), ("cpu", "child_cpu")):
            paired = expected[case]["paired_vive_over_stock"][stat]
            local = calc[case][key]
            assert local["lower_blocks"] == paired["below_one"]
            for q, n in zip(("q25", "median", "q75"), (paired["iqr"][0], paired["median"], paired["iqr"][1])):
                assert isclose(local["paired_vive_stock"][q], n, rel_tol=1e-14)
            for arm in ("stock", "vive"):
                assert isclose(local[arm + "_ms"]["median"], expected[case]["median_ms"][arm][key], rel_tol=1e-14)


def verify_gates():
    stock = json_file(STOCK_CONTROL)["workloads"]
    argv = json_file(HERE / "commands.json")
    metadata = json_file(HERE / "metadata.json")
    release = json_file(HERE / "admission/release.json")
    assert metadata["candidate_revision"] == release["candidate"] == "00f9b0215ad8bffc90def27bb54fe9c3012fb82f"
    timed_start = json_lines(HERE / "runs.jsonl")[0]["started_utc"]
    for role in ("public", "diagnostic"):
        phys = json_file(HERE / f"admission/{role}-duration.json")
        media = json_file(HERE / f"admission/{role}-media.json")
        children = json_lines(HERE / f"admission/{role}-media-commands.jsonl")
        wrap = json_lines(HERE / f"admission/{role}-duration-commands.jsonl")
        assert phys["candidate_revision"] == media["candidate_revision"] == metadata["candidate_revision"]
        assert phys["passed"] and media["passed"] and phys["finished_utc"] <= timed_start
        assert len(children) == 57 and len(wrap) == 7 and all(r["returncode"] == 0 for r in children + wrap)
        for case, facts in stock.items():
            cmd = argv[case]
            assert cmd["stock"][:3] == cmd["vive"][:3] == ["taskset", "-c", metadata["cpus"]]
            assert cmd["stock"][4:] == cmd["vive"][4:]
            assert sum(c["argv"] == [media["candidate"], *cmd["vive"][4:]] for c in children) == 1
            item = media["workloads"][case]
            assert (item["pictures"], item["pcm_samples"]) == (facts["expected_pictures"], facts["samples"])
            if role == "diagnostic":
                assert item["premux_checked"]
            left, right = (phys["workloads"][case][k] for k in ("stock", "candidate"))
            for name in ("tick_ns", "duration_ticks", "duration_element_hex", "format_duration", "output_bytes"):
                assert left[name] == right[name], (case, role, name)
            assert left["output_bytes"] == facts["output_file_bytes"]
            for item in (left, right):
                element = bytes.fromhex(item["duration_element_hex"])
                assert len(element) == 11 and element[:3] == bytes.fromhex("448988")
                assert struct.unpack(">d", element[3:])[0] == item["duration_ticks"]
                assert element in bytes.fromhex(item["segment_info_hex"])
                assert item["tick_ns"] == 1_000_000 and float(item["format_duration"]) == item["duration_ticks"] / 1000
    traces = tsv(HERE / "admission/premux.tsv")
    assert len(traces) == 258 and sum(s["samples"] for s in stock.values()) == 322008
    for case, facts in stock.items():
        for stream, expected in enumerate((facts["stock_video_premux_pts_dts_duration_size"],
                                           [r[1:] for r in facts["stock_pcm_premux_index_pts_dts_duration_size"]])):
            observed = [[int(r[k]) for k in ("pts", "dts", "duration", "size")] for r in traces
                        if r["case"] == case and int(r["stream"]) == stream]
            assert observed == expected


if __name__ == "__main__":
    verify_timing()
    verify_gates()
    print("144 observations, 72 pairs, six warmups, 258 pre-mux tuples and six qualified stock/public stdout headers verified.")
