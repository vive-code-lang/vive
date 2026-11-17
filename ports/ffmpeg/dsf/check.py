#!/usr/bin/env python3
"""Compare registered DSF packets, metadata, seeks and decoded channel signals."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from dsf.signals import CHANNELS, change, make, tags
from upstream.registered_client import link_client


def run(exe, opts, data):
    p = subprocess.run([exe, *opts], input=data, capture_output=True)
    return p.returncode, p.stdout, re.sub(rb"0x[0-9a-fA-F]+", b"0xPTR", p.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for opt in ("stock", "checked", "out"):
        parser.add_argument("--" + opt, type=Path, required=True)
    parser.add_argument("--object", type=Path, help="Test a registered object relinked into the stock build")
    parser.add_argument("--archive", type=Path)
    a = parser.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    fixture = a.out / "input.dsf"
    client = HERE / "probe.c"
    clients = [link_client(a.stock, client, a.out / "probe-stock")]
    if a.object:
        clients.append(link_client(a.stock, client, a.out / "probe-checked", [a.object], [a.archive]))
    else:
        clients.append(link_client(a.checked, client, a.out / "probe-checked"))
    encoders = (a.stock / "ffmpeg", a.checked / "ffmpeg")
    probes = (a.stock / "ffprobe", a.checked / "ffprobe")
    count = 0

    def compare(label, programs, opts, data=None):
        nonlocal count
        first, second = (run(p, opts, data) for p in programs)
        if first != second:
            for name, (rc, out, err) in (("stock", first), ("checked", second)):
                (a.out / (name + ".stdout")).write_bytes(out)
                (a.out / (name + ".stderr")).write_bytes(err)
            raise AssertionError((label, opts, first[0], second[0], first[2][:300], second[2][:300]))
        count += 1
        assert first[0] == 0, (label, first[2])
        return first[1]

    def native(label, wire, mode="file", quantum=17, fault=-1, action="-1"):
        fixture.write_bytes(wire)
        return compare(label, clients, [mode, fixture, str(quantum), str(fault), action])

    def media(label, wire, programs, opts, stream=False):
        fixture.write_bytes(wire)
        source = "pipe:0" if stream else str(fixture)
        return compare(label, programs, [*opts[0], source, *opts[1]], wire if stream else None)

    read = ["-v", "error", "-f", "dsf", "-i"]
    copy = (read, ["-map", "0:a:0", "-c:a", "copy", "-f", "data", "pipe:1"])
    decode = (read, ["-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"])
    assert compare("probe", clients, ["--scores"]) == b"probe cases 1649\n"
    stereo = make(2, 2, 1)[0]
    mono = [media(f"mono-{i}", make(1, 1, 1, channel_base=i)[0], encoders, decode)
            for i in range(max(CHANNELS))]
    assert len(set(mono)) == len(mono) and all(len(x) == 300 for x in mono)
    for layout, channels in enumerate(CHANNELS[1:], 1):
        expected = b"".join(mono[c][i:i + 4] for i in range(0, 300, 4) for c in range(channels))
        for bits in (1, 8):
            wire, packets, _ = make(channels, layout, bits)
            for stream in (False, True):
                label = f"layout-{layout}-order-{bits}-pipe-{stream}"
                assert media(label, wire, encoders, copy, stream) == b"".join(packets)
                assert media(label, wire, encoders, decode, stream) == expected
    print("14 layout/order combinations, file and pipe packet bytes and independent mono PCM.", flush=True)

    entries = ("stream=index,codec_name,codec_type,sample_rate,channels,channel_layout:"
               "stream_tags=title,comment:chapter=id,time_base,start,end:chapter_tags=title:format_tags=title")
    opts = (["-v", "error", "-show_entries", entries, "-of", "json", "-i"], [])
    wire = make(2, 2, 1, metadata=tags())[0]
    for stream in (False, True):
        meta = json.loads(media("id3", wire, probes, opts, stream))
        primary, *cover = meta["streams"]
        assert primary["index"] == 0 and primary["codec_name"] == "dsd_lsbf_planar"
        if stream:
            assert not cover and not meta.get("chapters") and not meta.get("format", {}).get("tags")
        else:
            assert cover[0]["index"] == 1 and cover[0]["codec_name"] == "png"
            assert cover[0]["tags"] == {"title": "Cover", "comment": "Cover (front)"}
            chapter = meta["chapters"][0]
            assert (chapter["start"], chapter["end"], chapter["tags"]) == (2, 40, {"title": "Chapter one"})
            assert meta["format"]["tags"] == {"title": "Surface DSF"}

    for samples, block in ((0, 32), (1, 32), (17, 17), (18, 17), (1023, 127), (1024, 128)):
        wire, packets, _ = make(3, 3, 8, samples=samples, block=block)
        trace = native("packet-shape", wire)
        assert all(p + b"\n" in trace for p in packets)
    wire = make(2, 2, 1, samples=257, block=32)[0]
    for mode in ("file", "pipe"):
        trace = native("seek", wire, mode, quantum=7, action="seek")
        assert b"seek 8192 " in trace and (mode == "pipe" or b"seek 64 0\n" in trace)
    print("ID3 text, cover and chapter with file/pipe seeking.", flush=True)

    cases = ((4, "Q", 27), (20, "Q", 65536), (28, "I", 0), (32, "Q", 48), (40, "I", 2),
             (44, "I", 1), (48, "I", 0), (48, "I", 91), (52, "I", 0), (52, "I", 3),
             (56, "I", 0), (60, "I", 3), (64, "Q", 0), (64, "Q", 256), (64, "Q", 599),
             (72, "I", 0), (72, "I", 1), (72, "I", 0xffffffff), (80, "I", 0),
             (84, "Q", 0), (84, "Q", 12), (84, "Q", 13), (84, "Q", 77), (84, "Q", 1 << 34))
    for mode in ("file", "pipe"):
        for offset, fmt, value in cases:
            native(f"field-{offset}-{value}", change(stereo, offset, fmt, value), mode)
        for n in (*range(0, 94, 3), 156, 197, 220, 222, 238, 251, len(stereo) - 1):
            native(f"truncate-{n}", stereo[:n], mode, 5)
            native(f"io-error-{n}", stereo, mode, 7, fault=n)
    for i in range(3):
        assert b"packet -12 " in native("allocation-failure", stereo, action=str(i))
    print(f"{count} stock/Surface pairs passed, including 1,649 signature cases.", flush=True)


if __name__ == "__main__":
    main()
