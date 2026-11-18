"""Compare registered MSF, MUSX and GENH demuxers with FFmpeg 8.1.1."""
import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.psx.check import callback_clients, compare, frames
from upstream.avclient import client_link


@dataclass(frozen=True)
class Case:
    format: str
    name: str
    wire: bytes
    codec: str
    rate: int
    channels: int


def msf(tag, channels, rate, payload):
    header = bytearray(64)
    header[:4] = b"MSF\0"
    struct.pack_into(">4I", header, 4, tag, channels, len(payload), rate)
    return header + payload


def atrac_silence(tag):
    stride = {4: 96, 5: 152, 6: 192}[tag]
    frame = bytearray(stride * 2)
    frame[0] = 0xa0  # Sound Unit ID 0x28, zero coded bands, gains and coefficients.
    if tag == 4:
        # Joint stereo reads the second unit backwards after twelve coupling bits.
        frame[-2] = 0x0c
    else:
        frame[stride] = 0xa0
    return frame * 8


def musx(version, platform, coding=b"----", channels=2):
    start = 2048 if version == 10 else 96
    h = bytearray(start)
    h[:4] = b"MUSX"
    struct.pack_into("<I", h, 8, version)
    h[16:20] = platform
    if version == 201:
        struct.pack_into("<I", h, 24, start)
    elif version != 10:
        struct.pack_into(">I" if platform == b"GC__" else "<I", h, 40, start)
    else:
        h[64:68] = coding
        struct.pack_into("<II", h, 72, channels, 24000)
    psx = version == 201 or platform in (b"PSP_", b"PS2_")
    rate = 32768 if platform == b"PSP_" else 44100 if platform in (b"PS3_", b"XB__") else 32000
    if version == 10 and coding in (b"DAT4", b"DAT8"):
        rate = 24000
    return Case("musx", f"{version}-{platform.decode()}-{coding.decode()}-{channels}",
                h + (frames(64) if psx else bytes(32 * channels * 24)),
                "adpcm_psx" if psx else "adpcm_ima_dat4", rate, channels)


def genh(tag, stride, channels, payload, dsp=0, header=64):
    offset = 160 if header else 2048
    h = bytearray(offset)
    h[:4] = b"GENH"
    struct.pack_into("<14I", h, 4, channels, stride, 32000, 0, 112, tag, offset, header,
                     64, 96, dsp, 0, 0, 0)
    # Each channel has its own big-endian DSP prediction coefficients.
    for ch in range(2):
        struct.pack_into(">16h", h, 64 + 32 * ch, *[(i - ch) * 3 for i in range(16)])
    return h + payload


def thp_packets():
    return [bytes([0, n, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 14, n]) for n in range(1, 9)]


def thp_wire(stride):
    blocks = [p[ch + i:ch + i + stride] for p in thp_packets()
              for i in range(0, 8, stride) for ch in (0, 8)]
    return genh(12, stride, 2, b"".join(blocks), dsp=1)


def rsd(version, tag, channels, payload):
    start = 128 if tag == b"GADP" or version == 2 else 2048
    h = bytearray(start)
    h[:8] = b"RSD" + str(version).encode() + tag
    struct.pack_into("<III", h, 8, channels, 16, 32000)
    if tag == b"GADP" or version == 2:
        struct.pack_into("<I", h, 24, start)
    return h + payload


def rsd_xma(version, groups, rate, samples, payload, seek=b"", trailer=b""):
    base = 32 if version == 3 else 40
    config = bytearray(base + 4 * len(groups))
    config[0:2] = bytes((version, len(groups)))
    struct.pack_into(">I", config, 12, rate)
    struct.pack_into(">I", config, base - 12, samples)
    for i, count in enumerate(groups):
        config[base + 4 * i] = count
    sections = struct.pack(">III", len(config), len(seek), len(payload))
    return rsd(6, b"XMA ", sum(groups), sections + config + seek + payload + trailer)


def specimens():
    for tag, name in ((0, "pcm_s16be"), (1, "pcm_s16le"), (3, "adpcm_psx"),
                      (4, "atrac3"), (5, "atrac3"), (6, "atrac3"), (7, "mp3")):
        body = (bytes.fromhex("fffb9000") + bytes(413)) * 12 if tag == 7 else frames(96)
        if name == "atrac3":
            body = atrac_silence(tag)
        yield Case("msf", str(tag), msf(tag, 2, 44100, body), name, 44100, 2)
    yield musx(201, b"PS2_")
    for version, platform in ((4, b"GC__"), (5, b"PS2_"), (6, b"XB__")):
        yield musx(version, platform)
    for platform in (b"PS2_", b"PSP_", b"XE__", b"PS3_"):
        yield musx(10, platform)
    for platform, coding, channels in ((b"PS3_", b"DAT4", 1), (b"WII_", b"DAT4", 2), (b"WII_", b"DAT8", 2)):
        yield musx(10, platform, coding, channels)
    for tag, name, stride in ((0, "adpcm_psx", 16), (1, "adpcm_ima_wav", 4), (11, "adpcm_ima_wav", 0),
                              (2, "adpcm_dtk", 16), (3, "pcm_s16be_planar", 8),
                              (4, "pcm_s16le_planar", 8), (5, "pcm_s8_planar", 4),
                              (6, "sdx2_dpcm", 1), (7, "adpcm_ima_ws", 4),
                              (10, "adpcm_aica", 4), (12, "adpcm_thp", 8),
                              (13, "pcm_u8", 2), (17, "adpcm_ima_qt", 34)):
        length = (36 if tag in (1, 11) else max(stride, 1)) * 2 * (129 if tag == 6 else 8)
        body = frames(16) if tag == 0 else bytes(length)
        yield Case("genh", str(tag), genh(tag, stride, 2, body, header=0 if tag == 13 else 64),
                   name, 32000, 2)
    yield Case("genh", "dsp-2", thp_wire(2), "adpcm_thp", 32000, 2)
    for version, tag, name, channels, payload in (
            (3, b"VAG ", "adpcm_psx", 2, frames(16)),
            (3, b"GADP", "adpcm_thp_le", 1, bytes(64)),
            (6, b"WADP", "adpcm_thp", 1, bytes(64)),
            (6, b"WADP", "adpcm_thp", 2, thp_wire(2)[160:]),
            (4, b"RADP", "adpcm_ima_rad", 2, bytes(320)),
            (2, b"XADP", "adpcm_ima_wav", 2, bytes(576)),
            (2, b"PCMB", "pcm_s16be", 2, frames(16)),
            (4, b"PCM ", "pcm_s16le", 1, frames(16))):
        yield Case("rsd", f"{version}-{tag.decode().strip()}-{channels}",
                   rsd(version, tag, channels, payload), name, 32000, channels)


def readout(tool, target, fmt=None):
    args = ["-v", "error"]
    if fmt:
        args += ["-f", fmt]
    args += ["-i", target]
    if tool == "ffprobe":
        return [*args, "-show_streams", "-show_packets", "-show_data_hash", "sha256", "-of", "json"]
    return ["-nostdin", *args, "-map", "0:a:0", "-f", "s16le", "pipe:1"]


def check(products, directory):
    clients = callback_clients(products, directory)
    rows = []
    for case in specimens():
        for variant, wire in (("full", case.wire), ("short-packet", case.wire[:-7]),
                              ("short-header", case.wire[:17])):
            path = directory / f"{case.format}-{case.name}-{variant}.{case.format}"
            path.write_bytes(wire)
            if variant == "full":
                for mode in ("file", "nomem", str(len(wire) - 5)):
                    code, trace, _ = compare(clients, "client", [case.format, path, mode], None)
                    assert code == 0 and (mode != "nomem" or b"header -12\n" in trace)
            for pipe in (False, True):
                stdin, target = (wire, "pipe:0") if pipe else (None, path)
                forced = None if variant == "full" else case.format
                code, raw, _ = compare(products, "ffprobe", readout("ffprobe", target, forced), stdin)
                dec, audio, _ = compare(products, "ffmpeg", readout("ffmpeg", target, forced), stdin)
                if variant == "full":
                    assert code == 0, (case.name, pipe, raw)
                    info = json.loads(raw)
                    stream, = info["streams"]
                    actual = stream["codec_name"], int(stream["sample_rate"]), stream["channels"]
                    assert actual == (case.codec, case.rate, case.channels), (case.name, pipe, actual)
                    assert info["packets"] and dec == 0 and audio, (case.name, pipe, dec)
                rows.append((case.format, case.name, variant, "pipe" if pipe else "file", code, dec, len(audio)))

    bad_headers = {
        "msf": msf(18, 2, 44100, b""),
        "musx": musx(7, b"PS2_").wire,
        "genh": genh(0, 0, 2, b""),
        "rsd": rsd(4, b"OGG ", 2, b""),
    }
    for fmt, wire in bad_headers.items():
        path = directory / (fmt + "-bad.bin")
        path.write_bytes(wire)
        code, trace, _ = compare(clients, "client", [fmt, path, "file"], None)
        assert code == 0 and b"header -" in trace
    # The original RSD callback discards the inner decoder configuration.
    # Exercise packet boundaries using a valid two-channel descriptor and two packets.
    xma = rsd_xma(4, [2], 32000, 2048, bytes(2048) + b"\x08" + bytes(2047), bytes(8), b"tail")
    path = directory / "blocks.rsd"
    path.write_bytes(xma)
    trace = subprocess.check_output([clients[1] / "client", "rsd", path, "file"])
    assert trace.count(b"packet 2048 size 2048") == 2 and b"size 4 " not in trace
    for pipe in (False, True):
        target, data = ("pipe:0", xma) if pipe else (path, None)
        raw = subprocess.check_output([products[1] / "ffprobe", *readout("ffprobe", target)],
                                      input=data, stderr=subprocess.PIPE)
        info = json.loads(raw)
        assert info["streams"][0]["codec_name"] == "xma2"
        assert [int(p["size"]) for p in info["packets"]] == [2048, 2048]
        assert info["packets"][1]["duration"] == 1024
    return rows


def corrected_interleave(stock, vive, directory):
    # AVIO's scalar reader discovers EOF on the next read after a full final
    # packet. Each interleave width preserves stock's final zero block.
    hashes = ["SHA256:" + hashlib.sha256(p).hexdigest() for p in [*thp_packets(), bytes(16)]]
    baseline = directory / "stride2.genh"
    baseline.write_bytes(thp_wire(2))
    pcm = subprocess.check_output([stock / "ffmpeg", *readout("ffmpeg", baseline)])
    assert pcm
    corrected = []
    for stride in (1, 4):
        wire = thp_wire(stride)
        path = directory / f"stride{stride}.genh"
        path.write_bytes(wire)
        for pipe in (False, True):
            stdin, target = (wire, "pipe:0") if pipe else (None, path)
            raw = subprocess.check_output([vive / "ffprobe", *readout("ffprobe", target)], input=stdin)
            assert [p["data_hash"] for p in json.loads(raw)["packets"]] == hashes
            audio = subprocess.check_output([vive / "ffmpeg", *readout("ffmpeg", target)], input=stdin)
            assert audio == pcm
            corrected.append((stride, "pipe" if pipe else "file", len(hashes), len(pcm)))

    missing = bytearray(thp_wire(2))
    struct.pack_into("<I", missing, 40, len(missing) + 1)
    path = directory / "missing-coefficients.genh"
    path.write_bytes(missing)
    refused = subprocess.run([vive / "ffprobe", *readout("ffprobe", path, "genh")], capture_output=True)
    assert refused.returncode == 1 and b"Invalid data" in refused.stderr
    client = directory / "coefficient-error"
    command = client_link(vive)
    command[command.index("ffprobe_g")] = str(client)
    command[1:1] = [str(HERE / "coefficient_error.c"), "-I" + str(vive), "-I" + str(vive / "src")]
    subprocess.run(command, cwd=vive, check=True)
    observed = subprocess.check_output([client, baseline], text=True)
    assert observed == "streams 1 coefficient allocation -12\n"
    return corrected


def xma_reference(stock, vive, samples, directory):
    reference = samples / "xma2/xma2-multistream-tail.xma"
    golden = reference.with_suffix(".pcm").read_bytes()
    source = reference.read_bytes()
    chunks = {}
    pos = 12
    while pos < len(source):
        tag, size = struct.unpack_from("<4sI", source, pos)
        chunks[tag] = source[pos + 8:pos + 8 + size]
        pos += 8 + size + (size & 1)
    fmt = chunks[b"fmt "]
    tag, channels, rate = struct.unpack_from("<HHI", fmt)
    assert tag == 0x166 and channels == 3
    reference_audio = subprocess.check_output([stock / "ffmpeg", *readout("ffmpeg", reference)])
    packets = chunks[b"data"]
    results = []
    for version in (3, 4):
        wire = rsd_xma(version, [2, 1], rate, len(golden) // (2 * channels),
                       packets, chunks[b"seek"], b"NEXT")
        path = directory / f"multistream-{version}.rsd"
        path.write_bytes(wire)
        for medium in ("file", "pipe"):
            target, data = (path, None) if medium == "file" else ("pipe:0", wire)
            raw = subprocess.check_output([vive / "ffprobe", *readout("ffprobe", target)], input=data)
            info = json.loads(raw)
            assert info["streams"][0]["channels"] == 3
            assert sum(int(p["size"]) for p in info["packets"]) == len(packets)
            audio = subprocess.check_output([vive / "ffmpeg", *readout("ffmpeg", target)], input=data)
            assert audio == reference_audio
            results.append((version, medium, len(packets), len(audio), audio == golden))
    return results


def fate(products, samples):
    reports = {}
    for name in ("rsd-demux", "adpcm-ima-rad"):
        for mode, build in zip(("stock", "vive"), products):
            subprocess.run(["make", "SAMPLES=" + str(samples), "fate-" + name], cwd=build, check=True,
                           stdout=sys.stderr)
            report = (build / "tests/data/fate" / (name + ".rep")).read_text().strip()
            assert report.split(":", 2)[1] == "0", report
            reports[mode + "/" + name] = report
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="FATE directory containing the rsd and xma2 samples")
    args = parser.parse_args()
    products = (args.stock.resolve(), args.vive.resolve())
    with tempfile.TemporaryDirectory() as scratch:
        directory = Path(scratch)
        report = {"differential": check(products, directory),
                  "dsp_interleave": corrected_interleave(*products, directory)}
        if args.samples:
            samples = args.samples.resolve()
            report["fate"] = fate(products, samples)
            report["xma2"] = xma_reference(*products, samples, directory)
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
