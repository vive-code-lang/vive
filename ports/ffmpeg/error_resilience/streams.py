"""Compare registered software decoders on damaged pictures from the FFmpeg FATE corpus."""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def shortened_vc1(data):
    """Keep the frame headers and shorten three noninitial pictures inside their coded payloads."""
    starts = [m.start() for m in re.finditer(b"\x00\x00\x01\x0d", data)]
    parts = [data[:starts[0]]]
    cuts = 0
    for i, (start, end) in enumerate(zip(starts, [*starts[1:], len(data)])):
        picture = data[start:end]
        if i and len(picture) > 150 and cuts < 3:
            picture = picture[:len(picture) // 3]
            cuts += 1
        parts.append(picture)
    return b"".join(parts)


def decode(exe, fmt, source, data):
    result = subprocess.run(
        [exe, "-hide_banner", "-nostdin", "-v", "warning", "-threads", "1", "-hwaccel", "none",
         "-f", fmt, "-i", source, "-map", "0:v:0", "-an", "-bitexact", "-f", "framecrc", "pipe:1"],
        input=data, capture_output=True, check=True,
    )
    # Preserve diagnostic values, including hexadecimal bitstream and decoder fields.
    log = re.sub(rb"(?<= @ )0x[0-9a-fA-F]+", b"<context>", result.stderr)
    return result.stdout, log


def compare(stock, vive, fmt, path):
    frames = 0
    for source, data in ((path, None), ("pipe:0", path.read_bytes())):
        reference = decode(stock, fmt, source, data)
        actual = decode(vive, fmt, source, data)
        for field, expected, seen in zip(("framecrc", "diagnostics"), reference, actual):
            if seen != expected:
                raise ValueError(f"{path.name} ({source}): {field} differ")
        count = sum(line.startswith(b"0,") for line in reference[0].splitlines())
        if not count:
            raise ValueError(f"{path.name} ({source}): no decoded frames")
        frames += count
    return frames


def check(stock, vive, samples):
    corpus = (
        ("h264", "h264/ref-pic-mod-overflow.h264"),
        ("mpegvideo", "mpeg2/sony-ct3.bs"),
        ("rm", "real/G2_with_SVT_320_240.rm"),
        ("asf", "wmv8/wmv8_x8intra.wmv"),
        ("vc1test", "vc1/SMM0005.rcv"),
    )
    sources = len(corpus)
    frames = sum(compare(stock, vive, fmt, samples / name) for fmt, name in corpus)
    with TemporaryDirectory(prefix="ffmpeg-er-streams-") as out:
        for name in ("SA00040", "SA00050", "SA10091", "SA10143", "SA20021", "ilaced_twomv"):
            source = samples / "vc1" / (name + ".vc1")
            damaged = Path(out) / source.name
            damaged.write_bytes(shortened_vc1(source.read_bytes()))
            frames += compare(stock, vive, "vc1", damaged)
            sources += 1
    return 2 * sources, frames


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "samples"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    comparisons, frames = check(args.stock.resolve(), args.vive.resolve(), args.samples.resolve())
    print(f"{comparisons} file and pipe comparisons matched across {frames} decoded frames.")
