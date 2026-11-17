"""Compare registered PlayStation demuxers with the pinned stock tools on files and pipes."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


@dataclass(frozen=True)
class Sample:
    format: str
    name: str
    data: bytes
    codec: str = "adpcm_psx"
    rate: int = 44100
    channels: int = 2


def frames(count):
    return b"".join(bytes((8, 0)) + bytes((i + j * 17) & 255 for j in range(14))
                    for i in range(count))


def specimens():
    body = frames(12)
    for mode, codec in ((2, "adpcm_psx"), (1, "pcm_s16le_planar")):
        h = bytearray(40)
        h[:4], h[32:36] = b"SShd", b"SSbd"
        struct.pack_into("<4I", h, 8, mode, 44100, 2, 16)
        struct.pack_into("<I", h, 36, len(body) + 64)
        yield Sample("ads", codec, h + body, codec)

    for channels, start in ((1, 48), (2, 128), (2, 4096)):
        h = bytearray(start)
        h[:4] = b"VAGp"
        struct.pack_into(">4I", h, 4, 4 if channels == 2 else 32, 0, len(body), 44100)
        if start == 4096:
            # Interleaved files put a second VAG header at the next 4 KiB boundary.
            data = h + h + frames(512)
        else:
            data = h + body
        yield Sample("vag", str(start), data, channels=channels)

    for channels in (1, 3):
        h = bytearray(2048)
        h[:4] = b"Svag"
        struct.pack_into("<4I", h, 4, len(body), 44100, channels, 16)
        yield Sample("svag", str(channels), h + body, channels=channels)

    h = bytearray(32)
    h[:4] = b"SVS\0"
    struct.pack_into("<I", h, 16, 3763)
    yield Sample("svs", "partial-last-packet", h + frames(516), rate=(3763 * 48000 + 4095) // 4096)

    for order, name in (("<", "little"), (">", "big")):
        h = bytearray(96)
        h[:4], h[32:36] = b"XVAG", b"fmat"
        for position, word in ((4, 96), (36, 28), (40, 2), (48, 168), (60, 44100)):
            struct.pack_into(order + "I", h, position, word)
        yield Sample("xvag", name, h + body)
        if name == "big":
            # MPEG-1 Layer III, 128 kb/s at 44.1 kHz. Empty granules decode as silence.
            mp3 = (bytes.fromhex("fffb9000") + bytes(413)) * 16
            yield Sample("xvag", "mp3", h + mp3, "mp3")

    for byte_count, name in ((80, "short-planar-tail"), (96, "exact-blocks")):
        h = bytearray(48)
        h[:4] = b" KPV"
        struct.pack_into("<5I", h, 4, byte_count, 48, 64, 44100, 2)
        yield Sample("vpk", name, h + body)


def alterations(sample):
    yield "missing-header", sample.data[:15]
    yield "short-audio", sample.data[:-13]
    pos, value = {
        "ads": (20, 0x7fffffff), "vag": (16, 0), "svag": (12, 9), "svs": (16, 0),
        "xvag": (36, 42), "vpk": (8, 2),
    }[sample.format]
    data = bytearray(sample.data)
    big = sample.format == "vag" or sample.format == "xvag" and sample.name != "little"
    struct.pack_into(">I" if big else "<I", data, pos, value)
    yield "invalid-field", data


def compare(products, program, args, stdin):
    outputs = []
    for build in products:
        result = subprocess.run([build / program, *args], input=stdin, capture_output=True, timeout=30)
        stderr = re.sub(rb"@ 0x[0-9a-fA-F]+", b"@ context", result.stderr)
        outputs.append((result.returncode, result.stdout, stderr))
    if outputs[0] != outputs[1]:
        raise AssertionError(f"{program} {args}: outputs differ\n"
                             f"stock {outputs[0][0]}, {outputs[0][1][:400]!r}, {outputs[0][2]!r}\n"
                             f"Vive {outputs[1][0]}, {outputs[1][1][:400]!r}, {outputs[1][2]!r}")
    return outputs[0]


def callback_clients(products, directory):
    clients = []
    for i, build in enumerate(products):
        target = directory / f"api-{i}"
        target.mkdir()
        command = client_link(build)
        command[command.index("ffprobe_g")] = str(target / "client")
        command[1:1] = [str(HERE / "callback_client.c"), "-I" + str(build), "-I" + str(build / "src")]
        subprocess.run(command, cwd=build, check=True)
        clients.append(target)
    return clients


def check(stock, vive, directory):
    products = (stock, vive)
    clients = callback_clients(products, directory)
    cases = []
    for sample in specimens():
        variants = [("full", sample.data), *alterations(sample)]
        for variant, data in variants:
            case = f"{sample.format}-{sample.name}-{variant}"
            path = directory / (case + ".bin")
            path.write_bytes(data)
            if variant == "full":
                for mode in ("file", "nomem", str(len(data) - 19)):
                    api, trace, _ = compare(clients, "client", [sample.format, path, mode], None)
                    assert api == 0
                    if mode == "nomem":
                        assert b"header -12\n" in trace
                    elif sample.name == "short-planar-tail" and mode == "file":
                        assert b"packet 16 size 32" in trace and b"seek 112 result 0" in trace
            for pipe in (False, True):
                stdin, source = (data, "pipe:0") if pipe else (None, str(path))
                flags = [] if variant == "full" else ["-f", sample.format]
                args = ["-v", "error", *flags, "-i", source]
                probe = ["-show_streams", "-show_packets", "-show_data_hash", "sha256", "-of", "json"]
                code, raw, _ = compare(products, "ffprobe", [*args, *probe], stdin)
                # ffprobe can exit between its opening brace and first stream on decoder refusal.
                info = json.loads(raw) if code == 0 else {}
                packets = info.get("packets", [])
                dec, audio, _ = compare(products, "ffmpeg",
                                        ["-nostdin", *args, "-map", "0:a:0", "-f", "s16le", "pipe:1"], stdin)
                if variant == "full":
                    assert code == 0 and packets, (case, pipe)
                    stream, = info["streams"]
                    assert (stream["codec_name"], int(stream["sample_rate"]), stream["channels"]) == (
                        sample.codec, sample.rate, sample.channels), (case, pipe, stream)
                    assert dec == 0 and audio, (case, pipe, dec)
                    if sample.name == "short-planar-tail":
                        assert [int(p["size"]) for p in packets] == [64, 64, 32]
                    if sample.format == "svs":
                        assert [int(p["size"]) for p in packets] == [8192, 64]
                        assert all("C" not in p["flags"] for p in packets)
                    if not pipe and sample.format == "vpk":
                        compare(products, "ffprobe", [*args, "-read_intervals", "0.002%+#1", *probe], None)
                cases.append({"case": case, "transport": "pipe" if pipe else "file",
                              "open": code, "packets": len(packets), "decode": dec, "pcm_bytes": len(audio)})
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), Path(directory)), indent=2))


if __name__ == "__main__":
    main()
