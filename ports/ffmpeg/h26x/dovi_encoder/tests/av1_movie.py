"""Round-trip Dolby Vision metadata through MP4 demux and the registered AV1 bitstream filter."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from bsf.temporal_framing.check import obu
from h26x.dovi.check import emdf, rpus
from mov.fixtures import box, boxes, rewrite

T35_DOLBY = bytes.fromhex("04 b5 00 3b 00 00 08 00")
SOURCES = ("mov/dovi-p5.mp4", "mov/dovi-p7-hvce.mp4", "hevc/dv84.mov")


def frames(data):
    at = int.from_bytes(data[6:8], "little")
    while at < len(data):
        size, stamp = struct.unpack_from("<IQ", data, at)
        at += 12
        yield stamp, data[at:at + size]
        at += size


def obus(packet):
    at = 0
    while at < len(packet):
        start = at
        header = packet[at]
        at += 1 + bool(header & 4)
        assert header & 2
        length = shift = 0
        while True:
            octet = packet[at]
            at += 1
            length |= (octet & 127) << shift
            if octet < 128:
                break
            shift += 7
        end = at + length
        yield (header >> 3) & 15, packet[start:end], packet[at:end]
        at = end


def movie(stock, work, ivf, payload):
    metadata = obu(5, T35_DOLBY + emdf(payload[1:]) + b"\x80")
    encoded = bytearray(ivf[:int.from_bytes(ivf[6:8], "little")])
    for stamp, packet in frames(ivf):
        parts = list(obus(packet))
        first_frame_obu = next(i for i, (kind, _, _) in enumerate(parts) if kind not in (1, 2))
        raw = [data for _, data, _ in parts]
        raw.insert(first_frame_obu, metadata)
        packet = b"".join(raw)
        encoded.extend(struct.pack("<IQ", len(packet), stamp) + packet)
    source, output = work / "metadata.ivf", work / "metadata.mp4"
    source.write_bytes(encoded)
    subprocess.run([stock / "ffmpeg", "-v", "error", "-nostdin", "-y", "-i", source,
                    "-map", "0:v:0", "-c", "copy", output], check=True)
    data = output.read_bytes()
    # The default muxer places moov after mdat. Growing the sample entry keeps chunk offsets valid.
    tags = [tag for tag, *_ in boxes(data, 0, len(data))]
    assert tags.index(b"mdat") < tags.index(b"moov")
    config = box(b"dvvC", bytes.fromhex("01 00 14 0d 10") + bytes(19))

    def sample_description(contents):
        entries, count = rewrite(contents[8:], [b"av01"], lambda body: box(b"av01", body + config))
        assert count == 1
        return box(b"stsd", contents[:8] + entries)

    data, count = rewrite(data, [b"moov", b"trak", b"mdia", b"minf", b"stbl", b"stsd"], sample_description)
    assert count == 1
    output.write_bytes(data)
    return output


def filter_packets(build, path, mode):
    command = [build / "ffmpeg", "-v", "error", "-nostdin", "-i", path, "-map", "0:v:0",
               "-c", "copy", "-bsf:v", "dovi_rpu=" + mode, "-f", "ivf", "pipe:1"]
    result = subprocess.run(command, capture_output=True, check=True)
    return result.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b"", result.stderr)


def check(stock, candidate, samples, work):
    ivf = (samples / "av1/film_grain.ivf").read_bytes()
    emitted = rewritten = total_bytes = 0
    for source in SOURCES:
        packet = next(rpus(stock, samples / source))
        path = movie(stock, work, ivf, packet)
        for build in (stock, candidate):
            info = json.loads(subprocess.check_output([build / "ffprobe", "-v", "error", "-of", "json",
                                                       "-show_entries", "stream_side_data", path]))
            side_data = info["streams"][0]["side_data_list"]
            assert any(record.get("dv_profile") == 10 for record in side_data)
        for mode in ("compression=none", "compression=limited", "compression=extended", "strip=1"):
            baseline, checked = (filter_packets(build, path, mode) for build in (stock, candidate))
            if checked != baseline:
                raise AssertionError(f"{source} {mode}: AV1 packets, timestamps or diagnostics differ")
            packets = list(frames(checked[0]))
            marked = sum(any(kind == 5 and data.startswith(T35_DOLBY) for kind, _, data in obus(packet))
                         for _, packet in packets)
            assert marked == (0 if mode == "strip=1" else len(packets))
            emitted += len(packets)
            rewritten += marked
            total_bytes += len(checked[0])
    print(f"Matched {emitted} AV1 packets and timestamps ({rewritten} retained metadata, "
          f"{emitted - rewritten} stripped, {total_bytes:,} IVF bytes).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.stock.resolve(), args.vive.resolve(), args.samples.resolve(), Path(directory))
