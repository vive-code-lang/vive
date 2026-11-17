"""Compare registered True Audio codecs and containers against a matching FFmpeg build."""
import argparse
import json
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile
import zlib

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from tta.build import CALLERS


def invoke(tool, args, data=b""):
    return subprocess.run([tool, "-v", "error", *args], input=data, capture_output=True)


def checked_pair(tools, args, data=b"", *, valid=True):
    stock, checked = [invoke(t, args, data) for t in tools]
    if valid and stock.returncode:
        raise RuntimeError((args, stock.stderr.decode(errors="replace")))
    normalize = lambda s: re.sub(rb"0x[0-9a-fA-F]+", b"<address>", s)
    if ((stock.returncode, stock.stdout, normalize(stock.stderr)) !=
            (checked.returncode, checked.stdout, normalize(checked.stderr))):
        raise AssertionError((args, stock.returncode, checked.returncode, len(stock.stdout),
                              len(checked.stdout), stock.stderr, checked.stderr))
    return stock


def audio(depth, channels, frames):
    randomizer = random.Random(4 * depth + channels)
    high = (1 << depth) - 1
    samples = (0, high, 1, high >> 1, 1 << (depth - 1))
    out = bytearray()
    for frame in range(frames):
        for channel in range(channels):
            if frame < len(samples):
                value = samples[(frame + channel) % len(samples)]
            else:
                value = (randomizer.getrandbits(depth) + frame * (channel + 1)) & high
            out += value.to_bytes(depth // 8, "little")
    return bytes(out)


def imports(directories):
    rows = {}
    for unit, names in CALLERS.items():
        for directory, checked in zip(directories, (False, True)):
            raw = subprocess.check_output(["nm", "-u", directory / (unit + ".o")], text=True)
            symbols = {line.split()[-1].lstrip("_") for line in raw.splitlines() if line.split()}
            actual = {s for s in symbols if s.startswith("vive_tta_")}
            if actual != ({"vive_" + n for n in names} if checked else set()):
                raise AssertionError((directory, unit, sorted(actual)))
            if checked:
                rows[unit] = sorted(actual)
    return rows


def short_packets(tools):
    # One frame has a 22-byte header, one seek entry and its CRC.
    args = ["-fflags", "+bitexact", "-f", "u8", "-ar", "245", "-ac", "1", "-i", "pipe:0",
            "-map_metadata", "-1", "-c:a", "tta", "-flags", "+bitexact", "-f", "tta", "pipe:1"]
    decode = ["-err_detect", "crccheck+explode", "-f", "tta", "-i", "pipe:0", "-f", "u8", "pipe:1"]
    rows = []
    for length in range(1, 9):
        source = bytes(length)
        packets, valid_crc = [], []
        for tool in tools:
            encoded = invoke(tool, args, source)
            assert encoded.returncode == 0
            size, = struct.unpack_from("<I", encoded.stdout, 22)
            packet = encoded.stdout[30:30 + size]
            stored, = struct.unpack_from("<I", packet, size - 4)
            valid = zlib.crc32(packet[:-4]) == stored
            decoded = invoke(tools[0], decode, encoded.stdout)
            if valid:
                assert decoded.returncode == 0 and decoded.stdout == source
            else:
                assert b"put_bits buffer too small" in encoded.stderr and decoded.returncode != 0
            valid_crc.append(valid)
            packets.append(packet)
        assert valid_crc[1] and packets[0][:-4] == packets[1][:-4]
        if valid_crc[0]:
            assert packets[0] == packets[1]
        rows.append(dict(samples=length, stock_crc=valid_crc[0], checked_crc=valid_crc[1]))
    return rows


def compare(stock, checked, samples, work):
    tools = [d / "ffmpeg" for d in (stock, checked)]
    probes = [d / "ffprobe" for d in (stock, checked)]
    fields = ["-show_entries", "stream=codec_name,sample_rate,channels,bits_per_raw_sample,duration_ts:"
              "packet=pts,duration,size,flags", "-of", "json"]
    result = {"imports": imports((stock, checked)), "short_packets": short_packets(tools),
              "generated": [], "external": [], "mutations": []}
    seed = b""
    for depth, channels, rate, count in ((8, 1, 245, 17), (8, 2, 245, 771), (16, 1, 245, 1028),
                                         (16, 2, 8000, 8362), (24, 2, 245, 517), (24, 6, 245, 1031)):
        fmt = "u8" if depth == 8 else f"s{depth}le"
        source = audio(depth, channels, count)
        args = ["-nostdin", "-fflags", "+bitexact", "-f", fmt, "-ar", str(rate), "-ac", str(channels),
                "-i", "pipe:0", "-map_metadata", "-1", "-c:a", "tta", "-flags", "+bitexact", "-f", "tta"]
        wire = checked_pair(tools, [*args, "pipe:1"], source).stdout
        files = [work / f"{i}.tta" for i in range(2)]
        for executable, destination in zip(tools, files):
            p = invoke(executable, ["-y", *args, destination], source)
            if p.returncode:
                raise RuntimeError(p.stderr)
        assert files[0].read_bytes() == files[1].read_bytes() == wire
        decode = ["-c:a", "pcm_" + fmt, "-f", fmt, "pipe:1"]
        assert checked_pair(tools, ["-f", "tta", "-i", "pipe:0", *decode], wire).stdout == source
        file_probe = json.loads(checked_pair(probes, [*fields, files[0]]).stdout)
        checked_pair(probes, ["-f", "tta", *fields, "pipe:0"], wire)
        if count > rate:
            skipped = checked_pair(tools, ["-ss", "1", "-i", files[0], *decode]).stdout
            assert skipped == source[rate * channels * (depth // 8):]
        result["generated"].append(dict(depth=depth, channels=channels, sample_rate=rate, samples=count,
                                        encoded_bytes=len(wire), packets=len(file_probe.get("packets", []))))
        if depth == 16 and channels == 1:
            seed = wire

    for label, data in (("short", seed[:15]), ("signature", b"ATA1" + seed[4:]),
                        ("header CRC", seed[:18] + bytes([seed[18] ^ 128]) + seed[19:]),
                        ("truncated packet", seed[:len(seed) // 2]), ("empty", b"")):
        for policy in ("ignore_err", "crccheck+explode"):
            p = checked_pair(tools, ["-err_detect", policy, "-f", "tta", "-i", "pipe:0",
                                     "-f", "s16le", "pipe:1"], data, valid=False)
            result["mutations"].append(dict(case=label, policy=policy, status=p.returncode, pcm_bytes=len(p.stdout)))

    if samples:
        for name, passwords in (("inside.tta", [None]), ("encrypted.tta", [None, "wrong", "ffmpeg"]),
                                ("luckynight-partial.tta", [None])):
            path = samples / "lossless-audio" / name
            for password in passwords:
                opts = [] if password is None else ["-password", password]
                p = checked_pair(tools, [*opts, "-i", path, "-f", "s16le", "pipe:1"],
                                 valid=name == "inside.tta" or password == "ffmpeg")
                result["external"].append(dict(file=name, password=password, status=p.returncode,
                                               pcm_bytes=len(p.stdout)))
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--checked", type=Path, required=True)
    cli.add_argument("--samples", type=Path)
    cli.add_argument("--report", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        report = compare(args.stock.resolve(), args.checked.resolve(), args.samples, Path(temporary))
    data = json.dumps(report, indent=2) + "\n"
    if args.report:
        args.report.write_text(data)
    else:
        print(data, end="")
