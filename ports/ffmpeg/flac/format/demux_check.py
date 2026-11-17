"""Compare FLAC streams, packets, metadata, chapters and seeks through both public tools."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import zlib


def comments(*fields):
    strings = [s.encode() for s in fields]
    return struct.pack("<I", 4) + b"Vive" + struct.pack("<I", len(fields)) + b"".join(
        struct.pack("<I", len(s)) + s for s in strings)


def cuesheet():
    def track(start, number, isrc):
        return struct.pack(">QB12s14xB12x", start, number, isrc, 1)
    return bytes(395) + b"\3" + track(0, 1, b"FIRST") + track(4096, 2, b"SECOND")


def picture():
    def chunk(kind, payload):
        return struct.pack(">I", len(payload)) + kind + payload + struct.pack(">I", zlib.crc32(kind + payload))
    image = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 0, 0, 0, 0))
             + chunk(b"IDAT", zlib.compress(b"\0\x80")) + chunk(b"IEND", b""))
    return (struct.pack(">II", 3, 9) + b"image/png" + struct.pack(">I", 5) + b"cover"
            + struct.pack(">IIIII", 1, 1, 8, 0, len(image)) + image)


def format_stream(blocks, audio):
    packets = [bytes([kind | (128 if i == len(blocks) - 1 else 0)]) +
               len(block).to_bytes(3, "big") + block for i, (kind, block) in enumerate(blocks)]
    return b"fLaC" + b"".join(packets) + audio


def specimens(stock, directory):
    pcm = b"".join(struct.pack("<h", (i * 251 + i // 17) % 65536 - 32768) for i in range(8193))
    path = directory / "source.flac"
    subprocess.run([stock / "ffmpeg", "-v", "error", "-f", "s16le", "-ar", "16000", "-ac", "1",
                    "-i", "pipe:0", "-c:a", "flac", "-frame_size", "256", "-y", path], input=pcm, check=True)
    stream = path.read_bytes()
    packets = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-show_packets",
                        "-show_entries", "packet=pts,pos", "-of", "json", path]))["packets"]
    first = int(packets[0]["pos"])
    info, audio = (0, stream[8:42]), stream[first:]
    seeks = b"".join(struct.pack(">QQH", int(p["pts"]), int(p["pos"])-first, 256) for p in packets[::4])
    valid = [
        ("plain", [info]),
        ("comment", [info, (4, comments("TITLE=Audio", "WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0x4tail",
                                        "REPLAYGAIN_TRACK_GAIN=-2.5 dB"))]),
        ("unusable-mask", [info, (4, comments("WAVEFORMATEXTENSIBLE_CHANNEL_MASK=0x40000"))]),
        ("empty-comments", [info, (4, b"\1")]),
        ("chapters", [info, (5, cuesheet()[:-12])]),
        ("pictures", [info, (6, picture())]),
        ("seektable", [info, (3, seeks + b"tail"), (1, bytes(132))]),
        ("seektable-first", [(3, seeks), info]),
        ("chapters-first", [(5, cuesheet()), info]),
        ("padding", [info, (17, b"unrecognized block")]),
    ]
    for name, blocks in valid:
        yield name, format_stream(blocks, audio), True
    yield "headerless", audio, True
    for name, blocks in [
        ("duplicate", [info, info]), ("short-info", [(0, bytes(33))]),
        ("padding-first", [(1, b"abc"), info]), ("comments-first", [(4, comments()), info]),
        ("truncated-track", [info, (5, cuesheet()[:447])]), ("missing-indices", [info, (5, bytes(432))]),
        ("short-picture", [info, (6, bytes(3))]),
    ]:
        yield name, format_stream(blocks, audio), False
    yield "truncated-block", b"fLaC\x80\0\0\x22" + bytes(23), False


def run(directory, program, args, data):
    p = subprocess.run([directory / program, *args], input=data, capture_output=True)
    # FFmpeg tags log messages with a fresh AVClass pointer on each run.
    return p.returncode, p.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ object", p.stderr)


def same_api(clients, args):
    ref, got = (run(c.parent, c.name, args, None) for c in clients)
    if ref != got or ref[0]:
        raise AssertionError((args, ref[0], got[0], ref[1][:150], got[1][:150], ref[2][-200:], got[2][-200:]))
    return ref[1]


def picture_callbacks(clients, directory):
    def block(codec, title, payload, declared=None, kind=3):
        return (struct.pack(">II", kind, len(codec)) + codec + struct.pack(">I", len(title)) + title +
                struct.pack(">IIIII", 0x03112233, 222, 8, 0, len(payload) if declared is None else declared) + payload)
    png = b"\x89PNG\r\n\x1a\n"
    samples = [
        (picture(), b""), (b"", b""), (bytes(33), b""), (bytes(42), b""),
        (block(b"a"*64, b"", png), b""), (block(b"unknown", b"secret", png), b""),
        (block(b"image/jpeg\0suffix", b"abc\0after", png), b""),
        (block(b"image/jpeg", b"cover", png+bytes(2000)), b""),
        (block(b"JPG", b"", b"abc", kind=27), b""),
        (block(b"image/png", b"cover", b"", declared=524288001), b""),
        (block(b"image/png", b"cover", b"abc", declared=5), b""),
        (block(b"PNG", b"", b"abc", declared=0), b""),
        (block(b"PNG", b"", png, declared=(1 << 24) + len(png)), bytes(31)),
        (block(b"PNG", b"large", png, declared=(1 << 24) + len(png)), bytes(range(256)) * 65536),
    ]
    observations = 0
    for i, (record, tail) in enumerate(samples):
        path = directory / "picture.bin"
        path.write_bytes(record + tail)
        variants = [(0, 1, 0, 0), (1, 1, 0, 0)]
        if tail:
            variants += [(0, 0, 0, 0), (1, 1, 1, 0)]
        elif i in (0, 7):
            variants += [(1, 1, 0, 1)]
        for explode, repair, strict, allocation in variants:
            args = ["--picture", path, *map(str, (len(record), explode, repair, strict, allocation))]
            same_api(clients, args)
            observations += 1
    return observations


def check(stock, checked, directory, clients=None):
    commands = successful = 0
    for name, stream, playable in specimens(stock, directory):
        path = directory / (name + ".flac")
        path.write_bytes(stream)
        if clients:
            same_api(clients, [path])
        for pipe in (False, True):
            source, data = ("pipe:0", stream) if pipe else (path, None)
            args = ["-v", "error", "-fflags", "+fastseek", "-f", "flac", "-i", source]
            tests = [("ffprobe", [*args, "-show_packets", "-show_data_hash", "crc32", "-show_streams",
                                  "-show_chapters", "-show_format", "-of", "json"]),
                     ("ffmpeg", ["-nostdin", *args, "-map", "0:a:0", "-f", "s16le", "pipe:1"])]
            if playable and not pipe:
                tests.append(("ffprobe", [*args, "-read_intervals", "0.19%+#3", "-show_packets",
                                           "-show_entries", "packet=pts,pos,size", "-of", "json"]))
            for tool, flags in tests:
                ref = run(stock, tool, flags, data)
                got = run(checked, tool, flags, data)
                if ref != got:
                    raise AssertionError((name, pipe, tool, ref[0], got[0], ref[2][-500:], got[2][-500:]))
                if playable and (ref[0] or not ref[1]):
                    raise ValueError(f"{name}: stock {tool} produced no playable observation")
                commands += 1
                successful += ref[0] == 0
    report = dict(commands=commands, successful_stock_commands=successful)
    if clients:
        report["direct_probe_scores"] = len(same_api(clients, []))
        report["picture_callbacks"] = picture_callbacks(clients, directory)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--checked", required=True, type=Path)
    p.add_argument("--clients", nargs=2, type=Path, metavar=("STOCK", "CHECKED"),
                   help="demux_api.c clients linked against the two builds")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        clients = [c.resolve() for c in a.clients] if a.clients else None
        print(json.dumps(check(a.stock.resolve(), a.checked.resolve(), Path(scratch), clients), indent=2))
