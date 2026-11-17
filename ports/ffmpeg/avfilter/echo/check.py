"""Exercise registered aecho through the FFmpeg CLI and caller-owned AVFrames."""
import argparse
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from y4m_build import ffmpeg_link

FORMATS = {"s16le": ("s16p", "h"), "s32le": ("s32p", "i"),
           "f32le": ("fltp", "f"), "f64le": ("dblp", "d")}


def samples(fmt, count):
    rng = random.Random(145)
    _, layout = FORMATS[fmt]
    width = struct.calcsize(layout)
    if layout in ("i", "h"):
        sign = 1 << (8 * width - 1)
        values = [-sign, sign - 1, -1, 0, 1]
        values += [rng.randrange(-sign, sign) for _ in range(47)]
    else:
        values = [0.0, -0.0, 1.0, -1.0, float("inf"), -float("inf"), float("nan")]
        values += [rng.uniform(-1.3, 1.3) for _ in range(47)]
    return b"".join(struct.pack("<" + layout, values[i % len(values)]) for i in range(count))


def compare(exes, args, data, label, *, refusal=None):
    runs = [subprocess.run([exe, *args], input=data, capture_output=True) for exe in exes]
    for run in runs:
        if refusal:
            if not run.returncode or run.stdout or refusal not in run.stderr:
                raise ValueError(f"{label}: unexpected refusal {run.returncode}: {run.stderr.decode()}")
        elif run.returncode:
            raise ValueError(f"{label}: {run.returncode}: {run.stderr.decode()}")
    expected, actual = runs
    if (expected.returncode, expected.stdout) != (actual.returncode, actual.stdout):
        first = next((i for i, pair in enumerate(zip(expected.stdout, actual.stdout)) if pair[0] != pair[1]),
                     min(len(expected.stdout), len(actual.stdout)))
        raise ValueError(f"{label}: first mismatch at byte {first}")
    return actual.stdout


def command(fmt, channels, graph, dest):
    return ["-v", "error", "-nostdin", "-filter_threads", "1", "-f", fmt, "-ar", "8000",
            "-ac", str(channels), "-i", "pipe:0", "-af", graph, "-c:a", "pcm_" + fmt, "-f", dest, "pipe:1"]


def probe(root, mode, temp):
    build = root / mode
    exe = temp / mode
    link = ffmpeg_link(build)
    link[link.index("ffmpeg_g")] = str(exe)
    args = [arg for arg in link[1:] if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    subprocess.run([link[0], "-I" + str(build), "-I" + str(root / ("src-" + mode)),
                    HERE / "check.c", *args], cwd=build, check=True)
    return exe


def check(root):
    names = ("stock", "vive")
    exes = [root / mode / "ffmpeg" for mode in names]
    pairs = records = refusals = api = 0
    for fmt, (planar, layout) in FORMATS.items():
        for ch, chunk, options, tail in [(1, 5, "1:1:1:0.5", 8),
                                         (2, 7, "0.42:0.87:0.001|5.5|3.125:0.9|0.47|0.31", 44),
                                         (10, 13, "1:1:263.5|oops|1.125:0.37||0.89", 2108)]:
            graph = f"aformat=sample_fmts={planar},asetnsamples=n={chunk}:p=0,aecho={options}"
            data = samples(fmt, 103 * ch)
            for dest in (fmt, "framecrc"):
                payload = compare(exes, command(fmt, ch, graph, dest), data, (fmt, ch, dest, options))
                if dest == "framecrc":
                    rows = [line for line in payload.splitlines() if line.startswith(b"0,")]
                    if len(rows) != (103 + chunk - 1) // chunk + (tail + 2047) // 2048:
                        raise ValueError(f"{fmt}: {len(rows)} frame records")
                    records += len(rows)
                elif len(payload) != (103 + tail) * ch * struct.calcsize(layout):
                    raise ValueError(f"{fmt}: incomplete tail")
                pairs += 1
    for graph, tail in [("aecho", 8000), ("aecho=decays=nan", 8000)]:
        data = samples("f64le", 87 * 2)
        out = compare(exes, command("f64le", 2, graph, "f64le"), data, graph)
        if len(out) != (87 + tail) * 2 * 8:
            raise ValueError(f"{graph}: missing tail")
        pairs += 1
    for options, refusal in [("delays=1|2:decays=0.5", b"Number of delays"),
                             ("delays=0", b"out of allowed range"), ("decays=1.1", b"out of allowed range"),
                             ("delays=bad:decays=bad", b"At least one"),
                             ("delays=nan", b"Nothing to echo"), ("delays=0.001", b"Nothing to echo")]:
        compare(exes, command("s16le", 1, "aecho=" + options, "s16le"), samples("s16le", 11), options, refusal=refusal)
        refusals += 1
    with tempfile.TemporaryDirectory() as directory:
        probes = [probe(root, mode, Path(directory)) for mode in names]
        for fmt, (planar, _) in FORMATS.items():
            for frames, ch in ((0, 1), (4, 10)):
                for rounding in (range(4) if frames else (0,)):
                    compare(probes, [planar, str(frames), str(ch), str(rounding)], samples(fmt, 11 * ch * frames),
                            (fmt, frames, ch, rounding))
                    api += 1
    print(f"{pairs} equal CLI outputs, {records} frame records, {refusals} matching refusals, {api} equal AVFrame traces")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("builds", type=Path)
    check(parser.parse_args().builds.resolve())
