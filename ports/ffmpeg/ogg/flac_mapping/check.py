"""Compare both registered FLAC-in-Ogg mappings through callbacks, ffprobe and decoded PCM."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from avclient import client_link
from flac_check import signal
from ogg.check import page


def probe(stock, build, exe):
    configured = (build / "ffbuild/config.mak").is_file()
    base = build if configured else stock
    objects = [] if configured else [build / "oggparseflac.o", build / "link/libvive_ogg_flac.a"]
    link = client_link(base)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [exe, "-std=c11", "-DHAVE_AV_CONFIG_H", "-I", base,
                     "-I", (base / "src").resolve(), HERE / "callback_probe.c", *objects]
    subprocess.run(link, cwd=base, check=True)
    return exe


def comments(*entries):
    def field(s):
        value = s.encode()
        return struct.pack("<I", len(value)) + value
    body = field("test") + struct.pack("<I", len(entries)) + b"".join(field(e) for e in entries)
    return b"\x84" + len(body).to_bytes(3, "big") + body


def source(stock, out):
    path = out / "source.flac"
    pcm = signal("correlated", 2, 192 * 18 + 27, 48000)
    subprocess.run([stock / "ffmpeg", "-y", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2",
                    "-i", "pipe:0", "-c:a", "flac", "-frame_size", "192", path], input=pcm, check=True)
    raw = path.read_bytes()
    packet_data = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-show_packets",
        "-show_entries", "packet=pos,size,duration", "-of", "json", path]))["packets"]
    frames = [(int(p["duration"]), raw[int(p["pos"]):int(p["pos"]) + int(p["size"])]) for p in packet_data]
    assert len(frames) == 19 and sum(d for d, _ in frames) * 4 == len(pcm)
    return raw[8:42], frames, pcm


def calls(executables, modern, frame):
    update = comments("TITLE=Renamed", "ARTIST=Éva")
    altered = lambda at, replacement: modern[:at] + replacement + modern[at + len(replacement):]
    histories = [
        [("h", modern[:i]) for i in range(len(modern))] +
        [("h", altered(5, b"\2")), ("h", altered(13, b"\x80")), ("h", altered(27, b"\0\0\0")),
         ("h", modern), ("h", altered(1, b"fake")), ("h", altered(9, b"junk")), ("h", modern + b"tail"),
         ("H", modern), ("h", frame), ("h", b"fLaC"), ("h", b"")],
        [("h", comments("TITLE=Original")), ("p", b"\x7fFLAC"), ("p", b"\x7fFLAC!"),
         ("p", b"\xffFLAC!"), ("p", update), ("p", b"\x04"), ("p", b"\x84\x00\x00"),
         ("p", comments()), ("p", frame), ("p", b""), ("h", b"\x04"), ("h", b"\x84\0\0"),
         ("h", update), ("P", comments("TITLE=Allocation")), ("h", b"")],
        [("L", b"fLaC"), ("l", b"fLaC"), ("l", b"\xff\xf8"), ("l", frame),
         ("l", frame[:5]), ("l", frame[:4] + b"\xff" + frame[5:]), ("l", frame)],
    ]
    count = 0
    for j, history in enumerate(histories):
        records = bytearray()
        for i, (call, data) in enumerate(history):
            records += struct.pack(">cBBBI", call.lower().encode(), call.isupper(), 3 + i % 11,
                                   255 if not data and j == 0 else 0, len(data)) + data
        traces = [subprocess.run([exe], input=records, capture_output=True, check=True).stdout
                  for exe in executables]
        a, b = [t.splitlines() for t in traces]
        assert len(a) == len(b) == len(history)
        for i, (x, y) in enumerate(zip(a, b)):
            assert x == y, (j, i, history[i], x, y)
        if j == 0:
            assert int(a[0].split()[1]) == 0 and int(a[1].split()[1]) < 0
            assert b"1/48000" in a[-8] and int(a[-4].split()[1]) == -12
        elif j == 2:
            assert [int(a[i].split()[1]) for i in (0, 1, 3)] == [-1, 1, 0]
        count += len(history)
    return count


def ogg_bytes(records):
    pages = []
    for i, (granule, payload) in enumerate(records):
        laces = [255] * (len(payload) // 255) + [len(payload) % 255]
        flags = (2 if i == 0 else 0) | (4 if i + 1 == len(records) else 0)
        pages.append(page(37821, i, flags, granule, laces, payload))
    return b"".join(pages)


def main(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    refs = [probe(stock, stock, out / "stock-callbacks"), probe(stock, checked, out / "checked-callbacks")]
    info, frames, pcm = source(stock, out)
    modern = b"\x7fFLAC\x01\x00\x00\x01fLaC\x00\x00\x00\x22" + info
    observed = calls(refs, modern, frames[0][1])
    packets, granule = [], 0
    for duration, packet in frames:
        granule += duration
        packets.append((granule, packet))
    fresh = [(0, modern), (0, comments("TITLE=Initial"))]
    current = fresh + packets
    legacy = [(0, b"fLaC"), (0, b"\x80\0\0\x22" + info)] + packets
    changed = current[:8] + [(current[7][0], comments("TITLE=Later")), (current[7][0], modern)] + current[8:]
    bad = [(0, modern[:5] + b"\x05" + modern[6:]), *current[1:]]
    cases = [(name, ogg_bytes(data), expected) for name, data, expected in
             [("modern", current, pcm), ("legacy", legacy, pcm), ("midstream-update", changed, pcm),
              ("invalid-version", bad, None)]]
    muxed = out / "stock-muxed.oga"
    subprocess.run([stock / "ffmpeg", "-y", "-v", "error", "-i", out / "source.flac", "-c", "copy",
                    "-f", "ogg", muxed], check=True)
    cases.append(("stock-muxed", muxed.read_bytes(), pcm))
    for name, data, expected in cases:
        path = out / (name + ".ogg")
        path.write_bytes(data)
        for tool, argv in [("ffprobe", ["-show_packets", "-show_streams", "-show_data", "-of", "json"]),
                           ("ffmpeg", ["-map", "0:a:0", "-f", "s16le", "pipe:1"])]:
            commands = [[build / tool, "-v", "error", "-f", "ogg", "-i", path, *argv] for build in (stock, checked)]
            procs = [subprocess.run(cmd, capture_output=True) for cmd in commands]
            outputs = [(p.returncode, p.stdout) for p in procs]
            assert outputs[0] == outputs[1], (name, tool, [p.stderr[:400] for p in procs])
            code, wire = outputs[0]
            if expected is None:
                assert code != 0, (name, tool)
            elif tool == "ffmpeg":
                assert code == 0 and wire == expected, (name, code, len(wire), len(expected))
            else:
                meta = json.loads(wire)
                assert code == 0 and meta["streams"][0]["codec_name"] == "flac" and meta["packets"]
    print(f"{observed} registered callback calls matched, {len(cases)} stock/Surface ffmpeg and ffprobe pairs matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    main(a.stock.resolve(), a.candidate.resolve(), a.out.resolve())
