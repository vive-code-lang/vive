"""Compare the registered common H.264/HEVC/VVC metadata entry points with pinned FFmpeg."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import struct
import subprocess

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Event:
    name: str
    op: str
    kind: int = 0
    data: bytes = b""
    flags: int = 0
    limit: int = -1
    skip: int = 0

    def wire(self):
        return struct.pack(">BBBBiI", ord(self.op), self.flags, self.kind, self.skip,
                           self.limit, len(self.data)) + self.data


def bits(value):
    value += "0" * (-len(value) % 8)
    return int(value, 2).to_bytes(len(value) // 8, "big")


def packing(kind, quincunx, interpretation, codec):
    wire = "10" + f"{kind:07b}{quincunx:01b}{interpretation:06b}" + "000100"
    if not quincunx and kind != 5:
        wire += "0" * 16
    return bits(wire + "0" * 8 + ("010" if codec == 0 else "1") + "0")


def grain(codec, separate=False, invalid=False):
    wire = "001" + str(int(separate))
    if separate:
        wire += "0101001" + "000010010001000000001001"
    wire += "010110" + "100" + "00000000" + ("111" if invalid else "001")
    # Two signed Exp-Golomb coefficients (+1, -1), one intensity interval.
    return bits(wire + "0000001011110111010011" + ("010" if codec == 0 else "1"))


def corpus():
    rng = random.Random(0x2645)
    events = []
    mastering = struct.pack(">8H2I", 100, 102, 200, 202, 300, 302, 5, 42000, 50000, 0)
    content = bytes.fromhex("1234abcd")
    ambient = bytes.fromhex("0000abcdc3501234")
    user = bytes(range(16)) + b"x264 - core 00001"
    for codec in (0, 1, 2):
        for kind in (19, 45, 47, 137, 144, 147, 148, 205):
            for size in (0, 1, 3, 4, 7, 8, 14, 23, 24, 32):
                # Two readers share a larger backing allocation and begin at a nonzero offset.
                events.append(Event(f"message/{codec}/{kind}/{size}", "D", kind,
                                    b"xx" + rng.randbytes(size), codec | 128, skip=2))
        for typ in range(8):
            for q, interpretation in ((0, 0), (0, 1), (1, 2)):
                events.extend((Event("frame packing syntax", "D", 45, packing(typ, q, interpretation, codec), codec | 128),
                               Event("publish packing", "F", flags=codec | 32)))
        for separate in (False, True):
            events.extend((Event("film grain syntax", "D", 19, grain(codec, separate), codec | 128),
                           Event("copy grain", "C", flags=codec),
                           Event("publish copied grain", "F", flags=codec | 16 | (32 if separate else 0)),
                           Event("publish grain again", "F", flags=codec)))
        events.append(Event("too many model values", "D", 19, grain(codec, invalid=True), codec | 128))
        for limit in (-1, 0, 8, 32, 128):
            events.extend((Event("source caption", "D", 4, bytes.fromhex("b5003147413934034100fc4142ff"), codec | 128),
                           Event("source LCEVC", "D", 4, bytes.fromhex("b40050001234"), codec),
                           Event("source unregistered", "D", 5, user, codec),
                           Event("source second user", "D", 5, user + b"!", codec),
                           Event("destination prior user", "D", 5, user + b"old", codec | 16),
                           Event("replace", "C", flags=codec, limit=limit),
                           Event("repeat replace", "C", flags=codec),
                           Event("consume copied user data", "A", flags=codec | 16, limit=limit),
                           Event("consume caption and LCEVC", "F", flags=codec, limit=limit),
                           Event("reset source", "R", flags=codec),
                           Event("reset again", "R", flags=codec)))
            events.extend((Event("unregistered-only source", "D", 5, user, codec | 128),
                           Event("destination with old allocation", "D", 5, user[::-1], codec | 16),
                           Event("replace after releasing old users", "C", flags=codec, limit=limit),
                           Event("reuse partially replaced destination", "C", flags=codec)))
        for strict in (0, 4):
            for prefer in (0, 8):
                flags = codec | strict | prefer
                for op in ("A", "F"):
                    events.extend((Event("mastering", "D", 137, mastering, flags | 128),
                                   Event("content light", "D", 144, content, flags),
                                   Event("initial HDR", op, flags=flags),
                                   Event("replacement content light", "D", 144, content[::-1], flags),
                                   Event("replace or preserve existing HDR", op, flags=flags)))
            for x, y, maximum, minimum in ((4, 42000, 49999, 1), (37000, 42000, 100000000, 50000),
                                            (37001, 42001, 100000001, 50001), (5, 5, 50000, 50000)):
                body = struct.pack(">8H2I", x, y, 200, 202, 300, 302, 5, 5, maximum, minimum)
                events.extend((Event("HDR range", "D", 137, body, codec | strict | 128),
                               Event("publish HDR range", "A", flags=codec | strict)))
        for val in (ambient, bytes(8), bytes.fromhex("00000001ffff0002"), bytes.fromhex("000000010002ffff")):
            events.extend((Event("ambient", "D", 148, val, codec | 128),
                           Event("ambient output", "A", flags=codec)))
        for limit in (0, 8, 32, 128):
            for kind, payload in ((137, mastering), (144, content), (148, ambient),
                                  (47, bytes.fromhex("4001a2")), (19, grain(codec))):
                events.extend((Event("seed metadata before allocation failure", "D", kind, payload, codec | 128),
                               Event("frame allocation failure", "F", flags=codec, limit=limit),
                               Event("retry frame", "F", flags=codec)))
                if kind in (137, 144, 148):
                    events.extend((Event("context allocation failure", "A", flags=codec, limit=limit),
                                   Event("retry context", "A", flags=codec)))
    return events


def client(build, asan=False):
    target = "shared-sei-probe" + ("-asan" if asan else "")
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", target], cwd=build, check=True)
    return build / target


def capture(exe, events):
    return subprocess.check_output([exe], input=b"".join(event.wire() for event in events)).splitlines()


def compare(stock, vive):
    suite = corpus()
    counts = Counter()
    expected = capture(client(stock), suite)
    actual = capture(client(vive), suite)
    for event, old, new in zip(suite, expected, actual, strict=True):
        if old != new:
            offset = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
            raise AssertionError(f"{event}: offset {offset}, stock={old[max(0, offset-20):offset+60]!r}, "
                                 f"candidate={new[max(0, offset-20):offset+60]!r}")
        counts[(event.op, int(old.split()[1]))] += 1
    return {op: {str(ret): n for (name, ret), n in counts.items() if op == name} for op in "DCRAF"}


def preferred_ambient(vive, asan):
    # Stock discards an ambient buffer on packet preference, then writes through
    # the discarded pointer. Check the specified retained output on the candidate.
    exe = client(vive, asan)
    for op in ("A", "F"):
        sequence = [Event("initial ambient", "D", 148, struct.pack(">IHH", 100, 200, 300), 128 | 8),
                    Event("install", op, flags=8),
                    Event("different ambient", "D", 148, struct.pack(">IHH", 700, 800, 900), 8),
                    Event("keep existing", op, flags=8)]
        rows = capture(exe, sequence)
        side = 2 if op == "A" else 1
        initial, retained = (rows[i].split(b"side:")[side] for i in (1, 3))
        if not initial.startswith(b"1 ") or initial != retained:
            raise AssertionError(f"packet-preferred ambient metadata changed during {op}")


def streams(stock, vive, samples):
    selected = {
        "h264": ("h264/crew_cif_timecode-2.h264",),
        "hevc": ("hevc-conformance/CONFWIN_A_Sony_1.bit", "hevc/hdr10_plus_h265_sample.hevc",
                 "hevc/hdr_vivid_h265_sample.hevc"),
        "vvc": ("vvc-conformance/PHSH_B_1.bit",),
    }
    results = {}
    for fmt, paths in selected.items():
        for rel in paths:
            source = samples / rel
            frames = ["-threads", "1", "-f", fmt, "-i", source, "-map", "0:v:0",
                      "-c:v", "rawvideo", "-bitexact", "-f", "framecrc", "pipe:1"]
            metadata = ["-threads", "1", "-f", fmt, "-show_frames", "-of", "json", source]
            def pair(tool, args):
                old, new = [subprocess.check_output([d / tool, "-v", "error", *args]) for d in (stock, vive)]
                if old != new:
                    raise AssertionError(f"{tool} output differs on {rel}")
                return old
            crc = pair("ffmpeg", frames)
            shown = json.loads(pair("ffprobe", metadata))["frames"]
            count = sum(line.startswith(b"0,") for line in crc.splitlines())
            if not count or len(shown) != count:
                raise AssertionError(f"missing frames for {rel}")
            results[rel] = {"frames": count, "side_data": sorted({d["side_data_type"] for frame in shown
                                                                   for d in frame.get("side_data_list", [])})}
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("vive", type=Path)
    cli.add_argument("--samples", type=Path)
    cli.add_argument("--asan", action="store_true")
    cli.add_argument("--report", type=Path)
    opt = cli.parse_args()
    stock, vive = opt.stock.resolve(), opt.vive.resolve()
    result = {"direct": compare(stock, vive)}
    preferred_ambient(vive, opt.asan)
    result["packet_preferred_ambient"] = {"destinations": ["context", "frame"], "asan": opt.asan}
    if opt.samples:
        result["streams"] = streams(stock, vive, opt.samples.resolve())
    if opt.report:
        opt.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
