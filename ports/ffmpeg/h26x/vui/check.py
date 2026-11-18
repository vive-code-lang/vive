"""Compare AVC/HEVC VUI metadata, bit consumption and diagnostics in FFmpeg 8.1.1."""
import argparse
import itertools
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FIELDS = ("sar_num sar_den aspect_idc aspect_present overscan_present overscan_appropriate "
          "video_present video_format full_range colour_present primaries transfer matrix "
          "chroma_present chroma_top chroma_bottom chroma_location").split()


def build_client(build, dest, *, vive, unchecked):
    codec = build / "libavcodec"
    archives = [codec / "libavcodec.a"]
    sources = [HERE / "api_client.c"]
    flags = []
    if unchecked:
        # Compile the real callback and the caller's matching GetBitContext
        # inline functions with the same cursor policy. The configured
        # variant below links the object already present in libavcodec.
        flags = ["-DHAVE_AV_CONFIG_H", "-DUNCHECKED_BITSTREAM_READER=1", "-I", build.parent / "link"]
        sources.append(build / "src/libavcodec/h2645_vui.c")
    if vive:
        archives.append(build.parent / "link/libvive_vui.a")
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    *flags, *sources, *archives, build / "libavutil/libavutil.a", "-lm", "-pthread",
                    "-o", dest], check=True)


def ue(value):
    code = f"{value + 1:b}"
    return "0" * (len(code) - 1) + code


def payload(aspect, overscan, video, colour, chroma, index, code):
    value = str(aspect)
    if aspect:
        value += f"{index:08b}"
        if index == 255:
            value += f"{(code * 257) & 65535:016b}{(65535 - code * 257) & 65535:016b}"
    value += str(overscan) + (str(code & 1) if overscan else "") + str(video)
    if video:
        value += f"{code & 7:03b}{code >> 3 & 1}{colour}"
        if colour:
            value += f"{code:08b}{(197 * code + 31) % 256:08b}{255 - code:08b}"
    value += str(chroma)
    if chroma:
        value += ue(code % 37) + ue((127 - code) % 57)
    return value


def cases():
    rng = random.Random(0x264265)

    def shape(name, code, offset, logical, physical):
        full = "1" * offset + code
        used = (len(full) + 7) // 8
        src = int(full.ljust(used * 8, "0"), 2).to_bytes(used, "big")
        size = (logical + 7) // 8 + 64
        data = (src + (rng.randbytes(size) if physical else bytes(size)))[:size]
        return name, logical, offset, rng.getrandbits(32), data

    for code in range(256):
        p = payload(1, 1, 1, 1, 1, code, code)
        offset = code % 8
        yield shape(f"index/colour {code}", p, offset, offset + len(p), True)
    for flags in itertools.product((0, 1), repeat=5):
        for offset in range(8):
            p = payload(*flags, 255, (offset * 37) % 256)
            yield shape(f"optional {flags}/{offset}", p, offset, offset + len(p), True)
    p = payload(1, 1, 1, 1, 1, 255, 63)
    for offset in range(8):
        for n in range(len(p) + 1):
            yield shape(f"truncated {offset}/{n}", p, offset, n, True)
    for i in range(4096):
        n = rng.randrange(193)
        raw = rng.randbytes((n + 7) // 8)
        padding = rng.randbytes(64) if i & 1 else bytes(64)
        yield f"random {i}", n, rng.randrange(n + 13), rng.getrandbits(32), raw + padding


def records(result):
    logs = []
    for line in result.splitlines():
        if line.startswith(b"log "):
            logs.append(line)
        else:
            yield tuple(logs), tuple(map(int, line.split()))
            logs = []


def direct(stock, vive, scratch, *, unchecked=False):
    entries = list(cases())
    request = b"".join(struct.pack(">III", n, pos, seed) + data for _, n, pos, seed, data in entries)
    requests = scratch / "vui-requests.bin"
    requests.write_bytes(request)
    results = []
    for build, role in ((stock, "stock"), (vive, "vive")):
        client = scratch / role
        build_client(build, client, vive=role == "vive", unchecked=unchecked)
        with requests.open("rb") as incoming:
            results.append(records(subprocess.check_output([client], stdin=incoming)))
    preserved = [0] * len(FIELDS)
    warnings = 0
    for (name, bits, pos, seed, data), a, b in zip(entries, *results, strict=True):
        if a != b:
            changed = {key: (left, right) for key, left, right in zip(["cursor", *FIELDS], a[1], b[1], strict=True)
                       if left != right}
            raise AssertionError((name, bits, pos, data.hex(), changed, a[0], b[0]))
        warnings += sum(b"Unknown SAR index" in line for line in a[0])
        for i, field in enumerate(a[1][1:]):
            preserved[i] += (field & 0xffffffff) == ((seed + 0x9e3779b9 * i) & 0xffffffff)
    return {"cases": len(entries), "sar_warnings": warnings, "preserved": dict(zip(FIELDS, preserved))}


def applications(stock, vive, samples):
    fields = ("codec_name,width,height,sample_aspect_ratio,color_range,color_space,"
              "color_primaries,color_transfer,chroma_location,pix_fmt")
    result = {}
    for path in samples:
        probes, decodes = [], []
        for build in (stock, vive):
            probe = subprocess.check_output([build / "ffprobe", "-v", "error", "-threads", "1",
                "-select_streams", "v:0", "-read_intervals", "%+#4", "-show_streams", "-show_frames",
                "-show_entries", f"stream={fields}:frame={fields}", "-of", "json", path])
            probes.append(json.loads(probe))
            decodes.append(subprocess.check_output([build / "ffmpeg", "-v", "error", "-threads", "1", "-i", path,
                "-map", "0:v:0", "-frames:v", "4", "-bitexact", "-f", "framecrc", "pipe:1"]))
        if probes[0] != probes[1] or decodes[0] != decodes[1]:
            raise AssertionError((path, "public metadata or decoded frame mismatch", probes))
        frames = sum(line.startswith(b"0,") for line in decodes[0].splitlines())
        if not frames:
            raise AssertionError((path, "no decoded frames"))
        result[path.name] = {"frames": frames, "stream": probes[0]["streams"][0]}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("samples", nargs="*", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    with tempfile.TemporaryDirectory() as work:
        report = direct(stock, vive, Path(work))
        report["unchecked_callback"] = direct(stock, vive, Path(work), unchecked=True)
    report["applications"] = applications(stock, vive, args.samples)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{report['cases']} reads per cursor mode, {report['sar_warnings']} configured and "
          f"{report['unchecked_callback']['sar_warnings']} unchecked SAR warnings, "
          f"{len(report['applications'])} decoded streams")
