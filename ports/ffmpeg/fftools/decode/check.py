"""Compare complete stock and checked decoder jobs, including encoder loopback and flush."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import tempfile


def observations(log):
    traces = defaultdict(list)
    for line in log.splitlines():
        context, found, observation = line.partition(b"decoder -> ")
        if found:
            traces[re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", context)].append(observation)
    return dict(traces)


def run(stock, candidate, work):
    inputs = [bytes((i * 17 + t * 31) & 255 for i in range(8 * 4 * 3)) for t in range(6)]
    (work / "in.rgb").write_bytes(b"".join(inputs))
    (work / "bad.rgb").write_bytes(b"".join(inputs[:3]) + b"partial")
    (work / "corrupt.rgb").write_bytes(b"partial")
    source = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "8x4", "-framerate", "5", "-i"]
    output = ["-fps_mode", "passthrough", "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo"]
    standard = [*source, "in.rgb"]
    loop = [*standard, "-map", "0:v", "-vf", "hflip", *output, "encoded.raw"]
    sink = ["-filter_complex", "[dec:0]vflip[out]", "-map", "[out]", *output, "pipe:1"]
    rows = []

    def compare(name, args, success, output_bytes=None, contains=None, count=None, file=None):
        samples = []
        for exe in (stock, candidate):
            if file:
                (work / file).unlink(missing_ok=True)
            p = subprocess.run([exe, "-y", "-nostdin", "-hide_banner", "-nostats", "-loglevel", "verbose",
                                "-debug_ts", *args], cwd=work, capture_output=True)
            if (p.returncode == 0) != success or (contains and contains not in p.stderr):
                raise ValueError((name, str(exe), p.returncode, p.stderr))
            samples.append((p.returncode, p.stdout, observations(p.stderr),
                            (work / file).read_bytes() if file else None))
        first, actual = samples
        if first != actual:
            raise ValueError((name, "output, decoder timestamps or exit status differed", [s[0] for s in samples]))
        pts = sum(map(len, actual[2].values()))
        if count is not None and pts != count:
            raise ValueError((name, "decoder observations", count, pts))
        if output_bytes is not None and len(actual[1]) != output_bytes:
            raise ValueError((name, "bytes", output_bytes, len(actual[1])))
        rows.append({"case": name, "status": actual[0], "output_bytes": len(actual[1]), "decoder_timestamps": pts})
        return actual[1]

    compare("video", [*standard, *output, "pipe:1"], True, 576, count=6)
    compare("input-rate-override", ["-r", "30000/1001", *standard, *output, "pipe:1"], True, 576, count=6)
    compare("loop-and-flush", ["-stream_loop", "1", *standard, *output, "pipe:1"], True, 1152,
            contains=b"Decoder returned EOF, resetting", count=12)
    looped = compare("loopback", [*loop, "-dec", "0:0", *sink], True, 576, count=12, file="encoded.raw")
    # The first job flips columns, and the loopback filter flips rows.
    rotated = b"".join(b"".join(frame[i:i + 3] for i in range(len(frame) - 3, -1, -3)) for frame in inputs)
    if looped != rotated:
        raise ValueError("loopback did not consume the first encoder's flipped frame")
    encoded = [*standard, "-map", "0:v", "-c:v", "mpeg4", "-pix_fmt", "yuv420p", "-bf", "2",
               "-threads", "1", "-f", "matroska", "delayed.mkv", "-dec", "0:0"]
    compare("loopback-delayed-codec", [*encoded, *sink], True, count=12)
    for name, codec, arg, message in [
        ("missing-output", [], "2:0", b"Invalid output file index"),
        ("missing-stream", [], "0:9", b"Invalid output stream index"),
        ("missing-loopback-codec", ["-c:v", "missing_decoder"], "0:0", b"No such decoder"),
    ]:
        compare(name, [*loop, *codec, "-dec", arg, *sink], False, contains=message)
    copy = [*standard, "-map", "0:v", "-c", "copy", "-f", "rawvideo", "copy.raw"]
    compare("loopback-streamcopy", [*copy, "-dec", "0:0", *sink], False, contains=b"has no encoder")
    damaged = [*source, "bad.rgb", *output, "pipe:1"]
    compare("damaged-packet", damaged, True, 288, contains=b"Error submitting packet to decoder", count=3)
    compare("error-rate", ["-max_error_rate", "0", *damaged], False, 288, contains=b"exceeds maximum", count=3)
    compare("abort-on-corrupt-input", ["-xerror", *source, "corrupt.rgb", *output, "pipe:1"], False, 0, count=0)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-decode-") as directory:
        rows = run(args.stock.resolve(), args.candidate.resolve(), Path(directory))
    text = json.dumps(rows, indent=2)
    if args.report:
        args.report.write_text(text + "\n")
    print(text)
