"""Compare the registered ffmpeg command with its stock build on complete jobs."""
import argparse
import json
from pathlib import Path
import re
import signal
import subprocess
import tempfile


def video(first, frames):
    header = b"YUV4MPEG2 W8 H4 F25:1 Ip A1:1 C420jpeg\n"
    return header + b"".join(b"FRAME\n" + bytes((first + j + i * 7) & 255 for i in range(48))
                             for j in range(frames))


def diagnostic(text):
    return re.sub(rb"0x[0-9a-fA-F]+", b"<address>", text)


def run_cases(stock, actual, folder):
    left, right = folder / "left.y4m", folder / "right.y4m"
    left.write_bytes(video(7, 8))
    right.write_bytes(video(61, 12))
    output = ["-c:v", "rawvideo", "-threads:v", "1", "-pix_fmt", "yuv420p", "-f", "rawvideo", "pipe:1"]
    quiet = ["-v", "error", "-nostdin"]
    cases = [
        ("no-arguments", [], b"", 1),
        ("version", ["-version"], b"", 0),
        ("unknown-option", [*quiet, "-unrecognized-vive-option"], b"", 1),
        ("missing-output", [*quiet, "-i", left], b"", 1),
        ("missing-input", [*quiet, "-i", folder / "missing.y4m", *output], b"", 1),
        ("unbound-output", [*quiet, "-i", left, "-filter_complex", "[0:v]null[orphan]", *output], b"", 1),
        ("automatic", [*quiet, "-i", left, *output], b"", 0),
        ("manual-map", [*quiet, "-i", left, "-i", right, "-map", "1:v:0", *output], b"", 0),
        ("optional-map", [*quiet, "-i", right, "-map", "0:a?", "-map", "0:v", *output], b"", 0),
        ("complex-label", [*quiet, "-i", left, "-filter_complex", "[0:v]hflip[v]", "-map", "[v]", *output],
         b"", 0),
        ("stdin", [*quiet, "-f", "yuv4mpegpipe", "-i", "pipe:0", "-vf", "hflip", *output], left.read_bytes(), 0),
        ("missing-map", [*quiet, "-i", left, "-map", "0:99", *output], b"", 1),
        ("empty-input", [*quiet, "-f", "yuv4mpegpipe", "-i", "pipe:0", *output], b"", 1),
    ]
    rows = []
    for name, args, data, expected_failure in cases:
        results = [subprocess.run([exe, *args], input=data, capture_output=True) for exe in (stock, actual)]
        a, b = results
        assert a.returncode == b.returncode and (a.returncode != 0) == bool(expected_failure), (
            name, a.returncode, b.returncode, a.stderr, b.stderr)
        assert a.stdout == b.stdout and diagnostic(a.stderr) == diagnostic(b.stderr), (
            name, len(a.stdout), len(b.stdout), a.stderr, b.stderr)
        if not expected_failure and name != "version":
            assert b.stdout, name
        rows.append({"case": name, "status": b.returncode, "stdout_bytes": len(b.stdout)})

    for index, exe in enumerate((stock, actual)):
        first, second = (folder / f"out{n}-{index}.raw" for n in (0, 1))
        subprocess.run([exe, *quiet, "-i", left, "-i", right, "-map", "0:v", *output[:-1], first,
                        "-map", "1:v", *output[:-1], second], check=True)
        if index:
            for i, output_file in enumerate((first, second)):
                assert output_file.read_bytes() == (folder / f"out{i}-0.raw").read_bytes()
    rows.append({"case": "two-output-trailers", "status": 0})
    return rows


def stopped(executable, source, key):
    cmd = [executable, "-hide_banner", "-stats_period", "0.05", "-re",
           "-i", source, "-c:v", "rawvideo", "-threads:v", "1", "-f", "rawvideo", "-y", "/dev/null"]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE) as child:
        try:
            while True:
                line = child.stderr.readline()
                if b"Press [q]" in line:
                    break
                assert line, ("did not start", child.poll())
            if key:
                child.stdin.write(b"q")
                child.stdin.flush()
            else:
                child.send_signal(signal.SIGINT)
            _, log = child.communicate(timeout=10)
            return child.returncode, log
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()


def check(stock, candidate, folder):
    rows = run_cases(stock, candidate, folder)
    source = folder / "playback.y4m"
    source.write_bytes(video(17, 125))
    for key, code in ((True, 0), (False, 255)):
        for exe in (stock, candidate):
            status, log = stopped(exe, source, key)
            assert status == code, (exe, key, status, log)
        rows.append({"case": "interactive-q" if key else "sigint", "status": code})
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    p.add_argument("--report", type=Path)
    options = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-command-") as tmp:
        rows = check(options.stock.resolve(), options.candidate.resolve(), Path(tmp))
    if options.report:
        options.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} complete ffmpeg jobs matched stock, including keyboard quit and SIGINT")
