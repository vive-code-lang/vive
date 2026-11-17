"""Compare all three demux timestamp log stages and the resulting media bytes."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import wave


def prepare(stock, folder, broad):
    video = bytearray(b"YUV4MPEG2 W16 H16 F4:1 Ip A1:1 C420jpeg\n")
    for frame in range(8):
        video.extend(b"FRAME\n")
        video.extend(bytes((x * 19 + frame * 7) % 256 for x in range(384)))
    (folder / "clock.y4m").write_bytes(video)
    if not broad:
        return
    with wave.open(str(folder / "clock.wav"), "wb") as out:
        out.setparams((1, 2, 8000, 0, "NONE", "uncompressed"))
        out.writeframes(bytes(range(256)) * 64)
    base = [stock, "-nostdin", "-hide_banner", "-v", "error", "-y", "-i", "clock.y4m",
            "-threads", "1", "-c:v", "mpeg4", "-bf", "2", "-g", "8", "-bitexact"]
    subprocess.run([*base, "delayed.mkv"], cwd=folder, check=True)
    segments = []
    for index, offset in enumerate(("0", "20")):
        path = folder / f"segment{index}.ts"
        subprocess.run([stock, "-nostdin", "-v", "error", "-y", "-i", "clock.y4m", "-r", "25",
                        "-threads", "1", "-c:v", "mpeg2video", "-bf", "2", "-g", "5", "-bitexact",
                        "-output_ts_offset", offset, "-f", "mpegts", path], cwd=folder, check=True)
        segments.append(path.read_bytes())
    (folder / "joined.ts").write_bytes(b"".join(segments))


def entries(broad):
    copy = ["-map", "0:v:0", "-c:v", "copy", "-f", "rawvideo", "-"]
    inputs = [
        ("base", []),
        ("copyts", ["-copyts", "-start_at_zero"]),
        ("offset", ["-itsoffset", "-0.5", "-copyts"]),
        ("fractional-scale", ["-itsscale", "1.5"]),
        ("loop", ["-stream_loop", "1"]),
        ("loop-with-offset", ["-copyts", "-start_at_zero", "-itsoffset", "0.25", "-stream_loop", "2"]),
        ("source-seek", ["-ss", "0.5"]),
        ("input-duration", ["-t", "0.75"]),
        ("pace", ["-readrate", "12", "-readrate_initial_burst", "0", "-readrate_catchup", "15"]),
        ("pace-burst", ["-readrate", "9", "-readrate_initial_burst", "0.5"]),
    ]
    result = [(name, [*opts, "-i", "clock.y4m", *copy]) for name, opts in inputs]
    if broad:
        for name, opts in [("audio-clock", []), ("audio-loop", ["-stream_loop", "1"]),
                           ("audio-scale-offset", ["-itsoffset", "0.03125", "-itsscale", "0.75", "-copyts"])]:
            result.append((name, [*opts, "-i", "clock.wav", "-threads", "1", "-c:a", "pcm_s16le", "-f", "s16le", "-"]))
        result.extend([
            ("b-frame-packets", ["-i", "delayed.mkv", *copy]),
            ("delayed-loop", ["-stream_loop", "1", "-i", "delayed.mkv", *copy]),
            ("discontinuity", ["-dts_delta_threshold", "1", "-i", "joined.ts", *copy]),
            ("keep-discontinuity", ["-copyts", "-i", "joined.ts", *copy]),
        ])
    return result


def observe(exe, folder, args):
    run = subprocess.run([exe, "-nostdin", "-hide_banner", "-nostats", "-v", "info", "-debug_ts", *args],
                         cwd=folder, capture_output=True)
    if run.returncode:
        raise RuntimeError((exe, run.returncode, run.stderr[-1800:].decode(errors="replace")))
    stages = [[], [], []]
    for line in run.stderr.splitlines():
        for i, name in enumerate((b"demuxer -> ", b"demuxer+tsfixup -> ", b"demuxer+ffmpeg -> ")):
            if name in line:
                stages[i].append(line.split(name, 1)[1])
                break
    assert run.stdout and all(stages)
    return run.stdout, stages


def check(stock, candidate, broad):
    with tempfile.TemporaryDirectory(prefix="ffmpeg-packet-input-") as temp:
        folder = Path(temp)
        prepare(stock, folder, broad)
        rows = []
        for name, args in entries(broad):
            a, b = [observe(exe, folder, args) for exe in (stock, candidate)]
            if a != b:
                raise ValueError((name, [len(x) for x in a[1]], [len(x) for x in b[1]], len(a[0]), len(b[0])))
            pts = [int(m[1]) for line in b[1][1] if (m := re.search(rb"pkt_pts:(-?\d+)\b", line))]
            if name == "loop":
                assert pts == list(range(16)), pts
            if name == "base":
                assert pts == list(range(8)) and len(b[0]) == 3072, (pts, len(b[0]))
            rows.append(dict(case=name, exit_code=0, bytes=len(b[0]), timestamp_stages=[len(stage) for stage in b[1]],
                             first_pts=pts[:3], last_pts=pts[-3:]))
        return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("--full", action="store_true")
    args = p.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.checked.resolve(), args.full), indent=2))
