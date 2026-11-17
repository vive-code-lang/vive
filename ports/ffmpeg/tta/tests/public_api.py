"""Compare the public TTA packet, frame, buffer and mux queue behavior of two FFmpeg builds."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def compile_client(build, output):
    command = client_link(build)
    command[command.index("-o") + 1] = output
    command[1:1] = ["-std=c11", "-I.", "-Isrc", HERE / "public_api.c"]
    subprocess.run(command, cwd=build, check=True)
    return output


def write_fixture(stock, work):
    # Three full TTA packets plus a short tail at 245 Hz.
    path = work / "seed.tta"
    pcm = b"".join(struct.pack("<hh", (i * 239) % 65536 - 32768, (i * 317) % 65536 - 32768)
                   for i in range(3 * 256 + 17))
    subprocess.run([stock / "ffmpeg", "-v", "error", "-y", "-f", "s16le", "-ar", "245",
                    "-ac", "2", "-i", "pipe:0", "-metadata", "title=public API", "-c:a", "tta", path],
                   input=pcm, check=True)
    return path


def cases(stock, work, samples):
    seed = write_fixture(stock, work)
    original = seed.read_bytes()
    rate, sample_count = struct.unpack_from("<II", original, 10)
    frame = rate * 256 // 245
    packets = (sample_count + frame - 1) // frame
    seek_crc = 22 + 4 * packets
    first_packet = seek_crc + 4
    first_size, = struct.unpack_from("<I", original, 22)

    for seek in (0, 1):
        yield f"generated-seek-{seek}", ["decode", seed, "-", 1, seek], True

    for label, position in (("header-crc", 18), ("seek-table-crc", seek_crc),
                            ("frame-crc", first_packet + first_size - 1)):
        fixture = work / f"{label}.tta"
        data = bytearray(original)
        data[position] ^= 1
        fixture.write_bytes(data)
        for strict in (0, 1):
            yield f"{label}-strict-{strict}", ["decode", fixture, "-", strict, 0], False
    short = work / "short-packet.tta"
    short.write_bytes(original[:first_packet + first_size - 11])
    for strict in (0, 1):
        yield f"short-packet-strict-{strict}", ["decode", short, "-", strict, 0], False

    # True Audio rounds declared precision up to a whole-byte sample lane.
    for precision in (9, 12, 15):
        data = bytearray(original)
        struct.pack_into("<H", data, 8, precision)
        struct.pack_into("<I", data, 18, zlib.crc32(data[:18]))
        fixture = work / f"precision-{precision}.tta"
        fixture.write_bytes(data)
        yield f"precision-{precision}", ["decode", fixture, "-", 1, 0], True

    for bits, channels, hz in ((8, 1, 8000), (8, 2, 44100), (16, 1, 245), (16, 2, 44100),
                               (16, 3, 245), (16, 4, 245), (16, 5, 245), (16, 6, 11025),
                               (24, 1, 44100), (24, 2, 8000), (24, 7, 245), (24, 8, 245),
                               (32, 6, 16000)):
        yield f"encode-{bits}-{channels}-{hz}", ["encode", bits, channels, hz], True
    for history in ("one-short", "two-short", "empty"):
        yield f"queue-{history}", ["queue", seed, history], True
    if samples:
        source = samples / "lossless-audio"
        for label, filename, password, seek, emits in (
                ("official", "inside.tta", "-", 0, True),
                ("official-seek", "inside.tta", "-", 1, True),
                ("partial", "luckynight-partial.tta", "-", 0, False),
                ("partial-seek", "luckynight-partial.tta", "-", 1, False),
                ("encrypted", "encrypted.tta", "ffmpeg", 0, True),
                ("encrypted-seek", "encrypted.tta", "ffmpeg", 1, True),
                ("wrong-password", "encrypted.tta", "incorrect", 0, False),
                ("empty-password", "encrypted.tta", "", 0, False),
                ("unset-password", "encrypted.tta", "-", 0, False)):
            yield label, ["decode", source / filename, password, 1, seek], emits


def compare(stock, checked, work, samples=None):
    work.mkdir(parents=True, exist_ok=True)
    clients = [compile_client(build, work / name) for build, name in
               ((stock, "stock-client"), (checked, "surface-client"))]
    records = []
    for label, args, emits in cases(stock, work, samples):
        transcripts, outputs = [], []
        for client in clients:
            output = work / f"{label}-{client.name}.bin"
            command = [client, args[0], output, *(str(value) for value in args[1:])]
            text = subprocess.check_output(command)
            (work / f"{label}-{client.name}.txt").write_bytes(text)
            transcripts.append(text)
            outputs.append(output.read_bytes())
        if transcripts[0] != transcripts[1] or outputs[0] != outputs[1]:
            raise AssertionError(f"{label}: public API trace or buffer bytes differ in {work}")
        if emits and not outputs[0]:
            raise AssertionError(f"{label}: stock produced no bytes in {work}")
        lines = transcripts[0].decode().splitlines()
        records.append({"case": label, "bytes": len(outputs[0]),
                        "packets": sum(line.startswith("packet ") for line in lines),
                        "frames": sum(line.startswith("frame ") for line in lines),
                        "retained_bytes": next((int(line.split()[1]) for line in lines
                                                if line.startswith("retained ")), 0),
                        "outcomes": [line for line in lines if line.startswith(
                            ("demux ", "open ", "seek ", "read-end ", "drain ", "write ", "trailer "))]})
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--checked", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="upstream FATE sample directory")
    parser.add_argument("--work", type=Path, help="keep client binaries, transcripts and buffers here")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        records = compare(args.stock.resolve(), args.checked.resolve(),
                          (args.work or Path(temporary)).resolve(), args.samples)
    if args.report:
        args.report.write_text(json.dumps(records, indent=2) + "\n")
    print(f"Matched {len(records)} TTA public API histories.")
