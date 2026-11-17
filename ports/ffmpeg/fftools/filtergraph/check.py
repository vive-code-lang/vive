"""Compare registered filtergraph binding, frame transfer and diagnostics with FFmpeg."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def run(stock, candidate):
    with tempfile.TemporaryDirectory() as temp:
        cwd = Path(temp)
        frames = bytes((17 * i + i // 19) & 255 for i in range(24 * 16 * 3 * 11))
        (cwd / "in.rgb").write_bytes(frames)
        (cwd / "right.rgb").write_bytes(bytes(c ^ 255 for c in frames))
        source = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "24x16", "-framerate", "5", "-i"]
        out = ["-threads", "1", "-c:v", "rawvideo", "-pix_fmt", "rgb24", "-f", "rawvideo", "pipe:1"]
        cases = [
            ("simple", [*source, "in.rgb", "-vf", "hflip,vflip", *out], 0),
            ("explicit", [*source, "in.rgb", *source, "right.rgb", "-filter_complex", "[1:v:0]hflip[out]", "-map", "[out]", *out], 0),
            ("unlabeled", [*source, "in.rgb", "-filter_complex", "vflip[out]", "-map", "[out]", *out], 0),
            ("labeled-transfer", [*source, "in.rgb", "-filter_complex", "[0:v]hflip[carry]", "-filter_complex", "[carry]vflip[out]", "-map", "[out]", *out], 0),
            ("unlabeled-transfer", [*source, "in.rgb", "-filter_complex", "[0:v]hflip[carry]", "-filter_complex", "vflip[out]", "-map", "[out]", *out], 0),
            ("latency", [*source, "in.rgb", "-debug_ts", "-vf", "hflip", *out], 0),
            ("empty-trim", [*source, "in.rgb", "-vf", "trim=start=100", *out], 0),
            ("no-stream", [*source, "in.rgb", "-filter_complex", "[0:a]null[out]", "-map", "[out]", *out], 1),
            ("missing-file-index", [*source, "in.rgb", "-filter_complex", "[99:v]null[out]", "-map", "[out]", *out], 1),
            ("missing-decoder", [*source, "in.rgb", "-filter_complex", "[dec:99]null[out]", "-map", "[out]", *out], 1),
            ("unconnected", [*source, "in.rgb", "-filter_complex", "[0:v]null[orphan]", "-map", "0:v", *out], 1),
        ]
        outcomes = []
        for name, args, failure in cases:
            level = "info" if name == "latency" else "error"
            results = [subprocess.run([p, "-nostdin", "-hide_banner", "-nostats", "-loglevel", level, *args],
                                      cwd=cwd, capture_output=True) for p in (stock, candidate)]
            a, b = results
            if a.returncode != b.returncode or bool(a.returncode) != bool(failure) or a.stdout != b.stdout:
                raise ValueError((name, a.returncode, b.returncode, len(a.stdout), len(b.stdout), a.stderr, b.stderr))
            if name == "latency":
                for log in (a.stderr, b.stderr):
                    assert log.count(b"filter_raw -> pts:") == 11, log
                    assert log.count(b"latency(") == 11, log
            elif name != "empty-trim":
                assert re.sub(rb"0x[0-9a-f]+", b"ADDR", a.stderr) == re.sub(rb"0x[0-9a-f]+", b"ADDR", b.stderr), name
            if not failure and name != "empty-trim":
                assert len(a.stdout) == len(frames), name
            outcomes.append(dict(case=name, exit_code=b.returncode, bytes=len(b.stdout)))
        return outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    options = parser.parse_args()
    print(json.dumps(run(options.stock.resolve(), options.candidate.resolve()), indent=2))
