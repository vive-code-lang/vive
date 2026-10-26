"""Read the actual Matroska Segment Info and compare FFprobe on both output transports."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

PORT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(PORT))
from recode.av.check import command
from reference import REVISION
from remux.check import good


def vint(data, offset, element_id=False):
    # EBML identifiers retain the leading length bit. Unsigned sizes discard it.
    first = data[offset]
    width = 9 - first.bit_length()
    value = int.from_bytes(data[offset:offset+width], "big")
    return (value if element_id else value - (1 << (7*width))), width


def children(data, start, end):
    while start < end:
        tag, n = vint(data, start, True)
        size, m = vint(data, start+n)
        body = start+n+m
        yield tag, start, body, min(body+size, end)
        start = body+size


def header(path):
    # The owned finite fixtures put Info in the first few hundred bytes.
    with path.open("rb") as f:
        data = f.read(65536)
    _, _, seg, seg_end = next(x for x in children(data, 0, len(data)) if x[0] == 0x18538067)
    _, begin, body, end = next(x for x in children(data, seg, seg_end) if x[0] == 0x1549A966)
    result = dict(info_offset=begin, info_element_hex=data[begin:end].hex(), duration_element=None)
    for tag, offset, payload, stop in children(data, body, end):
        if tag == 0x4489:
            value = struct.unpack({4:">f", 8:">d"}[stop-payload], data[payload:stop])[0]
            result["duration_element"] = dict(offset=offset, hex=data[offset:stop].hex(), ticks=value)
    return result


def observe(probe, path):
    fields = "format=duration:format_tags=DURATION:stream=index:stream_tags=DURATION"
    obs = json.loads(good([probe, "-v", "error", "-show_entries", fields, "-of", "json", path]).stdout)
    return dict(bytes=path.stat().st_size, segment_info=header(path), ffprobe=obs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for option in ("stock","vive","captures","work","report"):
        p.add_argument("--"+option, type=Path, required=True)
    p.add_argument("--app-revision", required=True)
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    probe = a.stock.with_name("ffprobe")
    records = {}
    for name in ("short", "medium", "large"):
        src = a.captures / (name+"-input.mkv")
        record = dict(input=observe(probe, src), nonseekable={}, seekable={})
        for arm, exe in (("stock", a.stock), ("vive", a.vive)):
            recorded_stdout = a.captures / f"{name}-{arm}.mkv"
            record["nonseekable"][arm] = observe(probe, recorded_stdout)
            out = a.work / f"{name}-{arm}-seekable.mkv"
            good(command(exe, src, out))
            record["seekable"][arm] = observe(probe, out)
        argv = command(a.stock, src, "-")
        result = subprocess.run([argv[0], "-v", "debug", *argv[3:]], check=True,
                                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        record["stock_header_debug"] = [line[line.index("] ")+2:] for line in result.stderr.decode().splitlines()
                                        if "get_metadata_duration " in line or "Write early duration " in line]
        records[name] = record
    result = dict(ffmpeg_revision=REVISION, app_revision=a.app_revision,
                  captures="nonseekable reopens original official captures; seekable is a fresh named-file control",
                  cases=records)
    a.report.write_text(json.dumps(result, indent=2)+"\n")
    for name, r in records.items():
        print(name, {t:[r[t][arm]["ffprobe"]["format"].get("duration") for arm in ("stock", "vive")]
                     for t in ("nonseekable","seekable")})
