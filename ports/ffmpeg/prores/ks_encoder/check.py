"""Compare complete packets emitted by stock and Surface-backed prores_ks."""
import argparse
import json
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import zlib


# Non-macroblock widths/heights exercise edge extension and right-edge
# slice partitioning. Alpha includes a constant region and changing samples.
CASES = (
    ("proxy-rate", "yuv422p10le", 64, 40, ("-profile:v", "proxy", "-mbs_per_slice", "4")),
    ("lt-quant", "yuv422p10le", 70, 39, ("-profile:v", "lt", "-qscale:v", "4", "-mbs_per_slice", "2")),
    ("hq-low-rate", "yuv422p10le", 130, 65, ("-profile:v", "hq", "-bits_per_mb", "128", "-mbs_per_slice", "8")),
    ("standard-fields", "yuv422p10le", 128, 64, ("-profile:v", "standard", "-flags", "+ildct", "-top", "1")),
    ("4444-color", "yuv444p10le", 96, 35, ("-profile:v", "4444", "-alpha_bits", "0", "-mbs_per_slice", "1")),
    ("4444-alpha8", "yuva444p10le", 63, 41, ("-profile:v", "4444", "-alpha_bits", "8", "-mbs_per_slice", "2")),
    ("4444xq-alpha16", "yuva444p10le", 77, 39, ("-profile:v", "4444xq", "-alpha_bits", "16", "-qscale:v", "5")),
    ("4444-alpha-fields", "yuva444p10le", 128, 66,
     ("-profile:v", "4444", "-alpha_bits", "16", "-flags", "+ildct", "-top", "0")),
    ("tagged-default-matrix", "yuv422p10le", 86, 44,
     ("-profile:v", "hq", "-qscale:v", "2", "-vendor", "TEST", "-quant_mat", "default",
      "-color_primaries", "bt2020", "-color_trc", "smpte2084", "-colorspace", "bt2020nc")),
)


def picture_sequence(fmt, width, height):
    data = bytearray()
    for frame in range(3):
        for plane in range(4 if fmt.startswith("yuva") else 3):
            columns = (width + 1) // 2 if "422" in fmt and plane in (1, 2) else width
            for y in range(height):
                for x in range(columns):
                    sample = ((7*x + 5*y + 57*frame + 201*plane) ^ (x*y + 17*frame)) & 1023
                    if plane == 3 and (y < height//4 or x >= columns//2):
                        sample = 0 if y < height//4 else 1023
                    data.extend(sample.to_bytes(2, "little"))
    return data


def encode(ffmpeg, ffprobe, movie, pixels, fmt, width, height, options):
    subprocess.run([ffmpeg, "-v", "error", "-y", "-f", "rawvideo", "-pixel_format", fmt,
                    "-video_size", f"{width}x{height}", "-framerate", "25", "-i", "pipe:0",
                    "-map", "0:v:0", "-threads:v", "2", "-c:v", "prores_ks", *options, movie],
                   input=pixels, check=True)
    meta = subprocess.check_output([ffprobe, "-v", "error", "-select_streams", "v:0",
                                    "-show_entries", "packet=pos,size,pts,dts,duration,flags",
                                    "-of", "json", movie], text=True)
    data = movie.read_bytes()
    result = []
    for packet in json.loads(meta)["packets"]:
        start, size = int(packet.pop("pos")), int(packet["size"])
        result.append((packet, data[start:start+size]))
    return result


def extend_fields(data, fmt, width, height, padded_height):
    result = bytearray()
    pos = 0
    for _ in range(3):
        for plane in range(4 if fmt.startswith("yuva") else 3):
            columns = (width + 1) // 2 if "422" in fmt and plane in (1, 2) else width
            row = columns * 2
            pixels = data[pos:pos+row*height]
            result.extend(pixels)
            for y in range(height, padded_height):
                last = max(0, height - 1 - ((height - 1 - y) & 1))
                result.extend(pixels[last*row:(last+1)*row])
            pos += row * height
    return result


def odd_field(stock, vive, work, height, fixed, top):
    # Upstream reads before its scratch rows when height == 32n+1. Its encoder
    # can provide an independent oracle on the same explicitly padded fields.
    fmt, width = "yuva444p10le", 48
    padded_height = (height + 31) & ~31
    options = ["-profile:v", "4444", "-alpha_bits", "16", "-flags", "+ildct", "-top", str(top)]
    if fixed:
        options += ["-qscale:v", "5"]
    data = picture_sequence(fmt, width, height)
    padded = extend_fields(data, fmt, width, height, padded_height)
    reference = encode(stock / "ffmpeg", stock / "ffprobe", work / "padded.mov",
                       padded, fmt, width, padded_height, options)
    actual = encode(vive / "ffmpeg", stock / "ffprobe", work / "odd-field.mov",
                    data, fmt, width, height, options)
    expected = [(meta, packet[:18] + height.to_bytes(2, "big") + packet[20:])
                for meta, packet in reference]
    if len(actual) != 3 or actual != expected:
        raise ValueError(f"height {height}: final field differs from the padded stock field")
    return [len(packet) for _, packet in actual]


def low_budget(stock, vive, work):
    # FFmpeg 8.1.1 aborts when this first high-entropy picture outgrows its
    # reservation. Enlarging only its initial packet buffer by either 32 or
    # 64 KiB yields these three complete native payloads.
    width, height = 268, 43
    rng = random.Random(444)
    pixels = b"".join(rng.randrange(1024).to_bytes(2, "little") for _ in range(3*2*width*height))
    packets = encode(vive / "ffmpeg", stock / "ffprobe", work / "low-budget.mov",
                     pixels, "yuv422p10le", width, height,
                     ("-profile:v", "hq", "-bits_per_mb", "128", "-mbs_per_slice", "8"))
    actual = [(len(data), zlib.crc32(data)) for _, data in packets]
    if actual != [(9975, 0x577f0d7f), (9997, 0x97933cd2), (9985, 0xe6cfa530)]:
        raise ValueError(f"short output reservation changed encoded payloads: {actual}")
    return [size for size, _ in actual]


def compare(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    help_args = ["-hide_banner", "-h", "encoder=prores_ks"]
    original_options = subprocess.check_output([stock / "ffmpeg", *help_args])
    checked_options = subprocess.check_output([vive / "ffmpeg", *help_args])
    if checked_options != original_options:
        raise ValueError("registered ProRes options differ from stock")
    counts = {}
    for name, fmt, width, height, options in CASES:
        pixels = picture_sequence(fmt, width, height)
        movie = work / (name + ".mov")
        expected = encode(stock / "ffmpeg", stock / "ffprobe", movie, pixels, fmt, width, height, options)
        actual = encode(vive / "ffmpeg", stock / "ffprobe", movie, pixels, fmt, width, height, options)
        if len(expected) != 3 or actual != expected:
            raise ValueError(f"{name}: different encoded packets or timestamps")
        counts[name] = [len(data) for _, data in actual]
    counts["interlaced-one-row"] = odd_field(stock, vive, work, 1, True, 0)
    counts["interlaced-33-fixed"] = odd_field(stock, vive, work, 33, True, 1)
    counts["interlaced-65-rate"] = odd_field(stock, vive, work, 65, False, 0)
    counts["low-budget-noise"] = low_budget(stock, vive, work)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="directory containing stock ffmpeg and ffprobe")
    parser.add_argument("--vive", type=Path, required=True, help="directory containing the checked ffmpeg")
    parser.add_argument("--work", type=Path, help="retain the generated comparison movies here")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        counts = compare(args.stock.resolve(), args.vive.resolve(), args.work or Path(temp))
    if args.report:
        args.report.write_text(json.dumps(counts, indent=2) + "\n")
    print(f"{sum(map(len, counts.values()))} packets matched in {len(counts)} encoder cases")
