"""Compare FFmpeg stream maps, terminal summaries, and progress files or pipes."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from encode.check import video


def observe(exe, work, args, output, progress):
    for name in [output, "progress.log"]:
        (work / name).unlink(missing_ok=True)
    result = subprocess.run([exe, "-nostdin", "-hide_banner", "-y", "-bitexact", "-progress", progress, *args],
                            cwd=work, capture_output=True)
    if result.returncode:
        raise RuntimeError((args, result.returncode, result.stderr))
    lines = result.stderr.splitlines()
    mapping = []
    if b"Stream mapping:" in lines:
        for line in lines[lines.index(b"Stream mapping:")+1:]:
            if not line.startswith(b"  "): break
            mapping.append(line)
    summary = next((line for line in reversed(lines) if b" elapsed=" in line), b"")
    summary = re.sub(rb"fps=\s*[\d.]+", b"fps=CLOCK", summary)
    summary = re.sub(rb" speed=.*? elapsed=.*", b" speed=CLOCK elapsed=CLOCK", summary)
    data = result.stdout if progress == "pipe:1" else (work / progress).read_bytes()
    reports, fields = [], {}
    for line in data.splitlines():
        key, value = line.split(b"=", 1)
        fields[key] = value
        if key == b"progress":
            reports.append(fields)
            fields = {}
    if fields or not reports or reports[-1].get(b"progress") != b"end" or b"speed" not in reports[-1]:
        raise ValueError(data)
    last = {k:(b"CLOCK" if k in (b"fps", b"speed") else v) for k,v in reports[-1].items()}
    return (mapping, summary, last, (work / output).read_bytes()), len(reports)


def check(stock, candidate):
    inp = ["-i", "in.y4m"]
    raw = ["-threads:v", "1", "-c:v", "rawvideo", "-f", "rawvideo", "out.raw"]
    jobs = [
        ("copied-audio", ["-nostats", "-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "in.pcm",
                         "-c", "copy", "-f", "s16le", "out.raw"], "pipe:1"),
        ("two-videos", [*inp, "-map", "0:v", "-map", "0:v", "-threads:v", "1", "-c:v", "rawvideo",
                        "-fflags", "+bitexact", "-f", "nut", "out.nut"], "progress.log"),
        ("complex", [*inp, "-filter_complex", "[0:v]hflip[mid]", "-filter_complex", "[mid]vflip[out]",
                     "-map", "[out]", *raw], "pipe:1"),
        ("attachment", [*inp, "-threads:v", "1", "-c:v", "ffv1", "-attach", "cover.txt",
                        "-metadata:s:t", "mimetype=text/plain", "-fflags", "+bitexact", "out.mkv"], "progress.log"),
        ("loopback", [*inp, "-map", "0:v", "-threads:v", "1", "-c:v", "mpeg4", "-bf", "2",
                      "-flags", "+bitexact", "-fflags", "+bitexact", "encoded.mkv", "-dec", "0:0",
                      "-filter_complex", "[dec:0]hflip[out]", "-map", "[out]", *raw], "pipe:1"),
        ("quiet-stats", ["-loglevel", "error", "-stats", *inp, *raw], "pipe:1"),
        ("periodic", ["-stats_period", "0.08", "-re", *inp, *raw], "progress.log"),
    ]
    receipts = []
    with tempfile.TemporaryDirectory(prefix="reports-") as tmp:
        work = Path(tmp)
        (work / "in.y4m").write_bytes(video(5))
        (work / "in.pcm").write_bytes(bytes(range(128)) * 17)
        (work / "cover.txt").write_text("subtitle attachment")
        for name, args, progress in jobs:
            a, n = observe(stock, work, args, args[-1], progress)
            b, m = observe(candidate, work, args, args[-1], progress)
            if a != b or (name == "periodic" and min(n, m) < 2):
                raise AssertionError((name, a[:-1], b[:-1], len(a[-1]), len(b[-1]), n, m))
            receipts.append(dict(case=name, maps=len(b[0]), reports=[n, m], bytes=len(b[-1])))
    return receipts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.stock.resolve(), a.candidate.resolve()), indent=2))
