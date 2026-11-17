"""Compare FFmpeg's registered join filter with its stock and channel-by-channel outputs."""
import argparse
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory


def pcm(index, channel, sample):
    return (index * 257 + channel * 67 + sample * (channel + 3) * 7) % 32749 - 16370


LAYOUTS = {"u8p": "u8", "s16p": "s16le", "s32p": "s32le", "s64p": "s32le",
           "fltp": "f32le", "dblp": "f64le"}


def encode(fmt, value):
    if fmt == "u8":
        return bytes([(value >> 8) + 128])
    if fmt == "s16le":
        return struct.pack("<h", value)
    if fmt == "s32le":
        return struct.pack("<i", value << 16)
    return struct.pack("<f" if fmt == "f32le" else "<d", value / 32768)


def input_files(root, specs, fmt):
    args, planes = [], []
    for stream, (layout, width, samples) in enumerate(specs):
        rows = [[pcm(stream, ch, t) for ch in range(width)] for t in range(samples)]
        data = bytearray()
        for row in rows:
            for value in row:
                data.extend(encode(fmt, value))
        path = root / str(stream)
        path.write_bytes(data)
        args.extend(["-f", fmt, "-ch_layout", layout, "-ar", "48000", "-i", path])
        planes.append(rows)
    return args, planes


def run(exe, args, graph, fmt, muxer):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_complex_threads", "1",
                           *args, "-filter_complex", graph, "-map", "[a]", "-c:a", "pcm_" + fmt,
                           "-f", muxer, "pipe:1"], capture_output=True)


def compare(stock, candidate):
    cases = [
        ("manual", [("stereo", 2, 1253), ("mono", 1, 1200)], "stereo", "0x0.FR-FL|01.0-FR", [(0, 1), (1, 0)]),
        ("fallback", [("stereo", 2, 4096), ("mono", 1, 4096), ("2.1", 3, 4096)], "5.1", "",
         [(0, 0), (0, 1), (1, 0), (2, 2), (2, 0), (2, 1)]),
        ("duplicate", [("stereo", 2, 551)], "stereo", "0.1-FL|0.1-FR", [(0, 1), (0, 1)]),
        ("wide", [("mono", 1, 4096)] * 10, "FL+FR+FC+LFE+BL+BR+SL+SR+TFL+TFR", "",
         [(i, 0) for i in [1, 2, 0, 3, 4, 5, 6, 7, 8, 9]]),
    ]
    count = 0
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, specs, layout, mapping, order in cases:
            for planar, fmt in LAYOUTS.items():
                args, planes = input_files(root, specs, fmt)
                formats = "".join(f"[{i}:a]aformat=sample_fmts={planar}[p{i}];" for i in range(len(specs)))
                labels = "".join(f"[p{i}]" for i in range(len(specs)))
                graph = formats + labels + f"join=inputs={len(specs)}:channel_layout={layout}"
                if mapping:
                    graph += ":map=" + mapping
                graph += "[a]"
                shortest = min(n for _, _, n in specs)
                oracle = b"".join(encode(fmt, planes[st][t][ch])
                                  for t in range(shortest) for st, ch in order)
                for muxer in (fmt, "framecrc"):
                    want, got = (run(exe, args, graph, fmt, muxer) for exe in (stock, candidate))
                    for result in (want, got):
                        if result.returncode:
                            raise ValueError(f"{name} {planar} {muxer}: {result.stderr.decode()}")
                    if got.stdout != want.stdout:
                        raise ValueError(f"{name} {planar} {muxer}: stock output differs")
                    if muxer == fmt and got.stdout != oracle:
                        raise ValueError(f"{name} {planar}: expected {len(oracle)} bytes in {order}, got {len(got.stdout)}")
                    count += 1

        inputs, _ = input_files(root, [("stereo", 2, 16)], "s16le")
        invalid = [
            ("1.0-FL", "Invalid input stream index"),
            ("0.0-FL|0.1-FL", "Multiple maps"), ("0.BR-FL", "not present in input stream"),
            ("0.4-FL", "Requested channel with index"), ("0.1-", "Invalid output channel"),
            ("0.0", "Missing separator"), ("0.NOCHANNEL-FL", "Invalid input channel"),
        ]
        for mapping, message in invalid:
            graph = f"[0:a]join=inputs=1:map={mapping}[a]"
            want, got = (run(exe, inputs, graph, "s16le", "s16le") for exe in (stock, candidate))
            if want.returncode == 0 or got.returncode != want.returncode or got.stdout != want.stdout:
                raise ValueError(f"{mapping}: different refusal")
            if any(message.encode() not in result.stderr for result in (want, got)):
                raise ValueError(f"{mapping}: missing diagnostic {message}")
    print(f"join: {count} matched raw PCM and framecrc outputs (all 6 planar formats), {len(invalid)} matching refusals")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    compare(args.stock, args.candidate)
