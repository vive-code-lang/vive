"""Compare packed MPEG-4 buffer lifetimes and AVPacket results through FFmpeg's public BSF API."""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from upstream.avclient import client_link

VOP = bytes.fromhex("000001b6")
USER = bytes.fromhex("000001b2")
A, B, C = (VOP + bytes([n])*6 for n in (41, 83, 119))
WRAPPED = ("av_new_packet", "av_packet_copy_props", "av_fast_realloc", "av_reallocp",
           "av_buffer_ref", "av_packet_make_writable")


def client(build, out, sanitize, provider=None, registration=None):
    link = client_link(build)
    link[link.index("ffprobe_g")] = str(out)
    if provider:
        link[link.index("-lvive_mpeg4_unpack")] = str(provider)
    if registration:
        link.insert(link.index("-lavcodec"), str(registration))
    subprocess.run([link[0], *(SAN if sanitize else []), "-I.", "-Isrc", HERE / "client.c",
                    *["-Wl,--wrap=" + sym for sym in WRAPPED], *link[1:]], cwd=build, check=True)


def send(data):
    return "S:" + data.hex()


def ffdata(text):
    return bytes.fromhex("".join(row.split(": ", 1)[1].split("  ", 1)[0]
                         for row in text.splitlines() if ": " in row))


def original_packets(stock, source):
    report = subprocess.check_output([stock / "ffprobe", "-v", "error", "-select_streams", "v:0",
        "-show_packets", "-show_streams", "-show_data", "-show_entries", "packet=data:stream=extradata",
        "-of", "json", source])
    info = json.loads(report)
    return ffdata(info["streams"][0].get("extradata", "")), [ffdata(p["data"]) for p in info["packets"]]


def cases(extra, originals):
    yield "original", extra, [op for packet in originals for op in (send(packet), "H")], None
    for size in (4, 18, 19, 20, 24, 255):
        follow = VOP + bytes([77]) * (size - 4)
        expected = [A, B, follow if size > 19 else C]
        yield "swap-" + str(size), extra, [send(A+B),"H","L",send(follow),"H","L",send(C),"H"], expected
    for offset in (0, 1, 9, 253, 254, 255, 256):
        packet = USER + b"U"*offset + b"p\0end"
        edited = packet.replace(b"p\0", b"\0\0") if offset < 255 else packet
        yield "marker-" + str(offset), packet, [send(packet),"H","L"], [edited]
    for suffix in (b"", b"\0", b"\0\0", b"\0\0\1", b"p", b"p\0"):
        pkt = USER + b"aa" + suffix
        yield "short-" + suffix.hex(), pkt, [send(pkt),"H"], [pkt.replace(b"p\0", b"\0\0")]
    packet = USER + b"p\0" + USER + b"abcp\0"
    yield "last-userdata", packet, [send(packet),"H"], [packet[:-2]+b"\0\0"]
    yield "overwritten-tail", extra, [send(A+B),"H",send(B+C+A),"H",send(C),"H"], [A,B,C+A]
    yield "flush", extra, [send(A+B),"H","F","L",send(C),"H"], [A,C]
    yield "pending-marker", extra, [send(A+B),"H",send(USER+b"p\0"),"H","L",send(C),"H"], [A,USER+b"\0\0",B]
    yield "marker-after-one", b"", [send(A+USER+b"p\0"),"H"], [A+USER+b"\0\0"]
    yield "marker-with-split", b"", [send(A+USER+b"p\0"+B),"H"], [A+USER+b"p\0"]
    yield "tail-allocation", extra, [send(A+B),"H",send(B+C),"!r1","R","L",send(A),"H"], [A,A]
    yield "writable-allocation", extra, [send(USER+b"p\0"),"!w1","H","L",send(A),"H"], None


def invoke(exe, extra, ops, readonly):
    env = os.environ.copy()
    if readonly:
        env["MPEG4_READONLY"] = "1"
    else:
        env.pop("MPEG4_READONLY", None)
    proc = subprocess.run([exe, extra.hex(), "R", *ops, "E","R","X","T","U","L"], env=env,
                          capture_output=True, check=True)
    return proc.stdout.decode(), re.sub(r"0x[0-9a-f]+", "PTR", proc.stderr.decode())


def run(stock, selected, work, original, sanitize):
    work.mkdir(parents=True, exist_ok=True)
    stock_exe, checked_exe = work / "stock", work / "vive"
    client(stock, stock_exe, sanitize)
    client(selected, checked_exe, sanitize)
    extra, packets = original_packets(stock, original)
    counts = Counter()
    with gzip.open(work / "traces.jsonl.gz", "wt") as raw:
        for name, config, ops, expected in cases(extra, packets):
            for readonly in (False, True):
                initial, changed = [invoke(exe, config, ops, readonly) for exe in (stock_exe, checked_exe)]
                assert initial == changed, (name, readonly, initial, changed)
                trace, log = initial
                rows = [r.split("\t") for r in trace.splitlines()]
                outputs = [r for r in rows if r[0] == "P"]
                held = [r for r in rows if r[0] == "T"]
                data = [bytes.fromhex(r[-1]) for r in outputs]
                assert [r[1:11] + r[12:] for r in outputs] == [r[1:11] + r[12:] for r in held], name
                assert all(r[2:] == ["1","1"] for r in rows if r[0]=="D")
                if expected is not None:
                    assert data == expected, (name, expected, data)
                if name.startswith("marker-") and config:
                    assert next(r for r in rows if r[0]=="C")[1] == expected[0].hex()
                if name == "tail-allocation" or (name == "writable-allocation" and readonly):
                    assert ["R", "-12", "1"] in rows
                    assert data == ([A, A] if name == "tail-allocation" else [A])
                    counts["physical_enomem"] += 1
                counts.update(contexts=1, packets=len(outputs), packet_bytes=sum(map(len,data)), held=len(held),
                              callbacks=sum(1 for r in rows if r[0]=="D"))
                print(json.dumps(dict(case=name,readonly=readonly,output=trace,log=log)), file=raw)
    result = dict(**counts, original_packets=len(packets), original_config_bytes=len(extra))
    (work / "summary.json").write_text(json.dumps(result, indent=2)+"\n")
    print(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("stock","vive","work","original"):
        parser.add_argument("--"+k, type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    a=parser.parse_args()
    run(a.stock.resolve(), a.vive.resolve(), a.work.resolve(), a.original.resolve(), a.sanitize)
