"""Compare early and finalized Matroska Segment Info on two-stream outputs."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import CASES, command
from custody import MUX, inspect, packet_contents
from recode.parallel_check import TRACE
from remux.check import compare_output, decoded, good, probe, same


def elements(data, start, end):
    def vint(pos, identifier):
        n = 9 - data[pos].bit_length()
        value = int.from_bytes(data[pos:pos+n], "big")
        return (value if identifier else value - (1 << (7*n))), n
    while start < end:
        tag, n = vint(start, True)
        size, m = vint(start+n, False)
        body = start+n+m
        yield tag, body, min(end, body+size)
        start = body+size


def info(path):
    # Info is in the first header of these fixtures, before any packet data.
    with path.open("rb") as f:
        data = f.read(65536)
    segment = next((a, b) for tag, a, b in elements(data, 0, len(data)) if tag == 0x18538067)
    parent = next((a, b) for tag, a, b in elements(data, *segment) if tag == 0x1549A966)
    fields = {tag: data[a:b] for tag, a, b in elements(data, *parent)}
    raw = fields.get(0x4489)
    return {"tick_ns": int.from_bytes(fields[0x2AD7B1], "big"),
            "duration_ticks": struct.unpack({4: ">f", 8: ">d"}[len(raw)], raw)[0] if raw else None}


def tags(ffprobe, path):
    return json.loads(good([ffprobe, "-v", "error", "-show_entries",
                            "format=duration:format_tags=DURATION:stream=index:stream_tags=DURATION",
                            "-of", "json", path]).stdout)


def fixtures(stock, corpus, work):
    sources = {name: corpus / (name+"-input.mkv") for name in CASES}
    base = sources["video_first_eof"]
    remux = [stock, "-v", "error", "-y", "-i", base]
    for label, hint in (("global", "00:00:00.222600000"), ("invalid", "invalid-duration"),
                        ("zero", "00:00:00.000000000")):
        path = work / (label+"-input.mkv")
        # The muxer reserves DURATION. Rename a same-width global tag in a
        # CRC-free fixture and verify the demuxed result before using it.
        good([*remux, "-map", "0", "-c", "copy", "-metadata", "VIVEHINT="+hint, "-write_crc32", "0", path])
        data = path.read_bytes()
        same("one global placeholder", data.count(b"VIVEHINT"), 1)
        path.write_bytes(data.replace(b"VIVEHINT", b"DURATION"))
        same("demuxed global hint", tags(stock.with_name("ffprobe"), path)["format"]["tags"]["DURATION"], hint)
        sources[label] = path
    extra = work / "unselected-input.mkv"
    good([*remux, "-stream_loop", "2", "-i", base, "-map", "0:v:0", "-map", "0:a:0", "-map", "1:a:0",
          "-c", "copy", extra])
    hints = [s["tags"]["DURATION"] for s in tags(stock.with_name("ffprobe"), extra)["streams"]]
    assert hints[2] > max(hints[:2]), hints
    sources["unselected"] = extra
    unknown = work / "unknown-input.mkv"
    unknown.write_bytes(good([*remux, "-map", "0", "-map_metadata", "-1", "-c", "copy",
                              "-f", "matroska", "-"]).stdout)
    observed = tags(stock.with_name("ffprobe"), unknown)
    assert "duration" not in observed["format"] and all(not s.get("tags") for s in observed["streams"])
    sources["unknown"] = unknown
    return sources


def refused_outputs(stock, app, src, stdin, work, name):
    ref = work / (name+"-stdout-stock.mkv")
    expected = info(ref)
    input_data = src.read_bytes() if stdin else None
    argv = command(stock, "-" if stdin else src, "-")
    argv[1:3] = ["-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts"]
    stock_log = subprocess.run(argv, input=input_data, capture_output=True, check=True, timeout=20).stderr
    clocks = [list(map(int, r)) for r in MUX.findall(stock_log.decode())]
    outcomes = {}
    for mode, env in (("cancel-full", {"VIVE_PARALLEL_CANCEL_FULL": "1"}),
                      ("write3", {"VIVE_ENCODE_FAIL": "write:3"})):
        dest = work / f"{name}-{mode}.mkv"
        r = subprocess.run(command(app, "-" if stdin else src, "-"), input=input_data,
                           env={**os.environ, **TRACE, **env}, capture_output=True, timeout=20)
        dest.write_bytes(r.stdout)
        dest.with_suffix(".log").write_bytes(r.stderr)
        same("controlled refusal", r.returncode, 1)
        trace = inspect(r.stderr.decode(), mode, clocks)
        same("header duration on refused stdout", info(dest), expected)
        if mode == "write3":
            for nofill in (False, True):
                actual = probe(stock.with_name("ffprobe"), dest, nofill=nofill)
                full = probe(stock.with_name("ffprobe"), ref, nofill=nofill)
                for stream in (0, 1):
                    n = sum(row[0] == stream for row in trace["submitted"][:2])
                    same("physical prefix", packet_contents(actual, stream), packet_contents(full, stream)[:n])
        outcomes[mode] = {"header": expected, "writes": trace["writes"],
                          "joined": trace["decoder_joined"], "released": trace["acquired_and_released"]}
    return outcomes


def run(stock, app, corpus, work, faults=False):
    work.mkdir(parents=True, exist_ok=True)
    ffprobe = stock.with_name("ffprobe")
    report = {}
    for name, src in fixtures(stock, corpus, work).items():
        row = report[name] = {"input": tags(ffprobe, src)}
        for mode in ("stdout", "file"):
            files, observations = [], []
            for arm, exe in (("stock", stock), ("vive", app)):
                path = work / f"{name}-{mode}-{arm}.mkv"
                argv = command(exe, "-" if name == "unknown" else src, "-" if mode == "stdout" else path)
                result = subprocess.run(argv, input=src.read_bytes() if name == "unknown" else None,
                                        capture_output=True, check=True, timeout=20)
                if mode == "stdout":
                    path.write_bytes(result.stdout)
                files.append(path)
                observations.append({**info(path), "format_duration": tags(ffprobe, path)["format"].get("duration")})
            same(name+" "+mode+" header and reopened duration", observations[1], observations[0])
            for nofill in (False, True):
                compare_output(name+" "+mode, probe(ffprobe, files[1], nofill=nofill),
                               probe(ffprobe, files[0], nofill=nofill))
            for kind, fmt in (("v", "yuv420p"), ("a", "")):
                same(name+" "+mode+" decoded "+kind, decoded(stock, files[1], kind, fmt),
                     decoded(stock, files[0], kind, fmt))
            row[mode] = observations[0]
        if faults and name in ("video_first_eof", "unknown"):
            row["refusals"] = refused_outputs(stock, app, src, name == "unknown", work, name)
    same("positive global hint before rounded trailer", report["global"]["stdout"]["duration_ticks"], 223)
    for name in ("invalid", "zero", "unselected"):
        same(name+" selected audio hint", report[name]["stdout"]["duration_ticks"], 418)
    same("no early estimate for untagged input", report["unknown"]["stdout"]["duration_ticks"], None)
    assert report["unknown"]["file"]["duration_ticks"] is not None
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock-build", "app", "corpus", "work"):
        p.add_argument("--" + arg, required=True, type=Path)
    p.add_argument("--faults", action="store_true", help="exercise cancellation and writes in a diagnostic build")
    a = p.parse_args()
    result = run(a.stock_build / "ffmpeg", a.app, a.corpus, a.work, a.faults)
    (a.work / "duration.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(result)} inputs matched on stdout and named files")
