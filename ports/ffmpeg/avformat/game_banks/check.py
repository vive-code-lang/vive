"""Qualify the registered FMOD and RedSpark inputs against FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.game_audio.check import Case, readout, thp_packets
from avformat.psx.check import callback_clients, compare, frames


def fsb(version, coding, channels, rate, samples, payload):
    header = bytearray(256)
    header[:4] = b"FSB" + str(version).encode()
    struct.pack_into("<III", header, 4, 1, len(header) - (24 if version == 3 else 48), len(payload))
    if version == 3:
        struct.pack_into("<I", header, 56, samples)
        struct.pack_into("<II", header, 72, coding, rate)
        struct.pack_into("<H", header, 86, channels)
    else:
        struct.pack_into("<I", header, 92, samples)
        struct.pack_into(">I", header, 96, coding)
        struct.pack_into("<I", header, 100, rate)
        struct.pack_into("<H", header, 110, channels)
    return header + payload


def redspark(rate, channels, loop, payload, frame_count, seed=0x639b40ae):
    header = bytearray(4096)
    header[:8] = b"RedSpark"
    struct.pack_into(">II", header, 60, rate, frame_count)
    header[78:80] = bytes([channels, loop])
    offset = 84 + 8 * channels + (16 if loop else 0)
    for ch in range(channels):
        if offset + 32 > len(header):
            break
        struct.pack_into(">16h", header, offset, *[(i - ch) * 3 for i in range(16)])
        offset += 46
    key = seed
    for pos in range(0, 4096, 4):
        word, = struct.unpack_from(">I", header, pos)
        struct.pack_into(">I", header, pos, key ^ word)
        if pos == 0:
            key = ((key << 11) | (key >> 21)) & 0xffffffff
        key = (key + ((key << 3) | (key >> 29))) & 0xffffffff
    return header + payload


def specimens():
    dsp = b"".join(x[ch + j:ch + j + 2] for x in thp_packets() for j in range(0, 8, 2) for ch in (0, 8))
    for version, coding, channels, codec, payload in (
            (3, 0x100, 1, "pcm_s16le", frames(264)), (3, 0x400100, 2, "pcm_s16le", frames(520)),
            (3, 0x400000, 2, "adpcm_ima_wav", bytes(72 * 8)), (3, 0x800000, 2, "adpcm_psx", frames(16)),
            (3, 0x2000000, 1, "adpcm_thp", bytes(64)), (3, 0x2000000, 2, "adpcm_thp", dsp),
            (4, 0x40000802, 2, "adpcm_thp", dsp)):
        yield Case("fsb", f"{version}-{coding:x}-{channels}", fsb(version, coding, channels, 44100, 112, payload),
                   codec, 44100, channels)
    for channels, loop in ((1, 0), (2, 0), (2, 1)):
        body = b"".join(p[:8 * channels] for p in thp_packets())
        yield Case("redspark", f"{channels}-{loop}", redspark(32000, channels, loop, body + b"trailer", 8),
                   "adpcm_thp", 32000, channels)


def check(products, directory, stock_sdk):
    clients = callback_clients((stock_sdk, products[1]), directory)
    rows = []
    for case in specimens():
        for variant, wire in (("full", case.wire), ("short-packet", case.wire[:-13]),
                              ("short-header", case.wire[:88])):
            path = directory / f"{case.format}-{case.name}-{variant}.bin"
            path.write_bytes(wire)
            if variant == "full":
                for mode in ("file", "nomem", str(len(wire) - 16)):
                    code, trace, _ = compare(clients, "client", [case.format, path, mode], None)
                    assert code == 0 and (mode != "nomem" or b"header -12\n" in trace)
            for pipe in (False, True):
                target, stdin = ("pipe:0", wire) if pipe else (path, None)
                forced = None if variant == "full" else case.format
                if (case.format == "fsb" and case.name.startswith("3-") and case.codec == "adpcm_thp"
                        and variant == "short-header"):
                    # FSB3 has enough bytes to declare a DSP stream at 88
                    # bytes, but none of its coefficients start before 104.
                    # Stock publishes uninitialized extradata after the failed read.
                    control, checked = (
                        subprocess.run([p / "ffprobe", *readout("ffprobe", target, forced)],
                                       input=stdin, capture_output=True) for p in products)
                    assert control.returncode == 0 and not json.loads(control.stdout)["packets"]
                    assert checked.returncode == 1 and b"Invalid data" in checked.stderr
                    rows.append(dict(format=case.format, case=case.name, variant=variant,
                                     medium="pipe" if pipe else "file", stock_open=0, open=1,
                                     correction="missing coefficients"))
                    continue
                opened, raw, _ = compare(products, "ffprobe", readout("ffprobe", target, forced), stdin)
                decoded, pcm, _ = compare(products, "ffmpeg", readout("ffmpeg", target, forced), stdin)
                if variant == "full":
                    assert opened == decoded == 0 and pcm
                    info = json.loads(raw)
                    stream, = info["streams"]
                    assert (stream["codec_name"], int(stream["sample_rate"]), stream["channels"]) == (
                        case.codec, case.rate, case.channels)
                    if case.format == "redspark":
                        assert [p["duration"] for p in info["packets"]] == [14] * 8
                rows.append(dict(format=case.format, case=case.name, variant=variant,
                                 medium="pipe" if pipe else "file", open=opened, decode=decoded, pcm_bytes=len(pcm)))

    bad = (("fsb", fsb(2, 0, 2, 44100, 1, b"")), ("fsb", fsb(4, 1, 2, 44100, 1, b"")),
           ("redspark", redspark(96001, 1, 1, b"", 1)), ("redspark", redspark(32000, 255, 0, b"", 1)))
    for i, (fmt, wire) in enumerate(bad):
        path = directory / f"bad-{fmt}-{i}.bin"
        path.write_bytes(wire)
        code, trace, _ = compare(clients, "client", [fmt, path, "file"], None)
        assert code == 0 and b"header -" in trace
    return rows


def real_samples(products, directory, samples):
    stock, vive = products
    original = samples / "redspark/jingle04_partial.rsd"
    code, crc, _ = compare(products, "ffmpeg",
                           ["-v", "error", "-i", original, "-c:a", "copy", "-f", "crc", "pipe:1"], None)
    assert code == 0 and crc == (vive / "src/tests/ref/fate/redspark-demux").read_bytes()
    subprocess.run(["make", "SAMPLES=" + str(samples), "fate-redspark-demux"], cwd=vive, check=True,
                   stdout=sys.stderr)
    receipt = (vive / "tests/data/fate/redspark-demux.rep").read_text().strip()
    assert receipt.split(":", 2)[1] == "0"

    xma = samples / "xma2/xma2-multistream-tail.xma"
    wav = xma.read_bytes()
    chunks = {}
    pos = 12
    while pos < len(wav):
        tag, n = struct.unpack_from("<4sI", wav, pos)
        chunks[tag] = wav[pos + 8:pos + 8 + n]
        pos += 8 + n + (n & 1)
    _, channels, rate = struct.unpack_from("<HHI", chunks[b"fmt "])
    control = subprocess.check_output([stock / "ffmpeg", *readout("ffmpeg", xma)])
    assert control
    rows = []
    for tag in (0x40001001, 0x00001005, 0x40001081, 0x40200001):
        wire = fsb(4, tag, channels, rate, len(control) // (2 * channels), chunks[b"data"])
        path = directory / f"{tag:x}.fsb"
        path.write_bytes(wire)
        for pipe in (False, True):
            target, stdin = ("pipe:0", wire) if pipe else (path, None)
            raw = subprocess.check_output([vive / "ffprobe", *readout("ffprobe", target)], input=stdin)
            info = json.loads(raw)
            assert info["streams"][0]["codec_name"] == "xma2" and info["streams"][0]["channels"] == channels
            assert sum(int(p["size"]) for p in info["packets"]) == len(chunks[b"data"])
            decoded = subprocess.check_output([vive / "ffmpeg", *readout("ffmpeg", target)], input=stdin)
            assert decoded == control
            rows.append((hex(tag), "pipe" if pipe else "file", len(decoded)))
    return {"redspark_fate": receipt, "xma2": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--stock-sdk", type=Path, help="Stock build with static libraries if --stock contains only binaries")
    parser.add_argument("--vive", required=True, type=Path)
    parser.add_argument("--samples", type=Path)
    args = parser.parse_args()
    products = (args.stock.resolve(), args.vive.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        result = {"differential": check(products, directory, (args.stock_sdk or args.stock).resolve())}
        if args.samples:
            result.update(real_samples(products, directory, args.samples.resolve()))
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
