"""Compare FFmpeg's silence removal output bytes, frame boundaries and timestamps."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


def signal(fmt, channels):
    code = "f" if fmt == "f32" else "d"
    data = bytearray()
    for i in range(643):
        for ch in range(channels):
            phase = (i if i < 60 else i + ch * 7) % 72
            value = 0.0
            if 11 <= phase < 26 or 34 <= phase < 42 or 50 <= phase < 58:
                value = (0.2 + ((i * 31 + ch * 11) % 39) / 100.0) * (-1 if (i + ch) % 2 else 1)
            if i in (221, 375) and ch == 0:
                value = float("nan") if i == 221 else float("inf")
            if i >= 600:
                value = 0.0
            data.extend(struct.pack("<" + code, value))
    return bytes(data)


def render(exe, fmt, channels, graph, dest, data):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", "1",
                           "-f", fmt + "le", "-ar", "1000", "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_" + fmt + "le", "-f", dest, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, selected):
    frames = kept = comparisons = 0
    scenarios = [
        (1, 0, 0, 0, 0, "any", "all", "write", ""),
        (2, 0, 5, 0, 0.003, "all", "all", "copy", ""),
        (0, -1, 0, 5, 0.005, "any", "any", "write", ""),
        (0, 2, 0, 2, 0.004, "all", "all", "copy", ""),
        (1, -1, 7, 3, 0.006, "any", "all", "write", ":enable='not(between(n,3,9))'"),
        (2, 2, 1, 4, 0.007, "all", "any", "copy", ""),
    ]
    for fmt in ("f32", "f64"):
        for mode in ("avg", "rms", "peak", "median", "ptp", "dev"):
            for i, (start, stop, lead, tail, window, smode, tmode, timestamp, disable) in enumerate(scenarios):
                channels = 1 if i in (0, 2) else 3
                data = signal(fmt, channels)
                graph = (f"asetnsamples=n={7+i*4}:p=0,asetpts=PTS+9,"
                         f"silenceremove=start_periods={start}:stop_periods={stop}:start_threshold=0.1:"
                         f"stop_threshold=0.1:start_duration=0.002:stop_duration=0.006:start_silence={lead/1000}:"
                         f"stop_silence={tail/1000}:start_mode={smode}:stop_mode={tmode}:timestamp={timestamp}:"
                         f"detection={mode}:window={window}{disable}")
                for dest in (fmt + "le", "framecrc"):
                    baseline, actual = (render(exe, fmt, channels, graph, dest, data) for exe in (stock, selected))
                    for cmd in (baseline, actual):
                        if cmd.returncode:
                            raise RuntimeError(f"{fmt}/{graph}: {cmd.returncode}: {cmd.stderr.decode()}")
                    if actual.stdout != baseline.stdout:
                        pos = next((j for j, (a, b) in enumerate(zip(actual.stdout, baseline.stdout)) if a != b),
                                   min(len(actual.stdout), len(baseline.stdout)))
                        raise ValueError(f"{fmt}/{graph}/{dest}: mismatch at byte {pos}, sizes "
                                         f"{len(actual.stdout)} selected and {len(baseline.stdout)} stock")
                    if dest == "framecrc":
                        frames += sum(row.startswith(b"0,") for row in actual.stdout.splitlines())
                    else:
                        kept += len(actual.stdout)
                    comparisons += 1
        data = signal(fmt, 2)
        live = ("asetnsamples=n=13:p=0,asendcmd=c='0.1 silenceremove@trim stop_threshold 0.42',"
                "silenceremove@trim=stop_periods=-1:stop_duration=0.003:stop_threshold=0.01:window=0")
        for graph in ("silenceremove", live):
            records = [render(exe, fmt, 2, graph, fmt + "le", data) for exe in (stock, selected)]
            for command in records:
                command.check_returncode()
            if records[0].stdout != records[1].stdout or (graph == "silenceremove" and records[0].stdout != data):
                raise ValueError(f"{fmt}/{graph}: passthrough or runtime update mismatch")
            comparisons += 1
    print(f"silenceremove: {comparisons} matching outputs, {frames} frame records, {kept} retained PCM bytes")


def check_live(stock, selected):
    from upstream.api_client import build_test_client
    source = Path(__file__).with_name("live.c")
    with tempfile.TemporaryDirectory() as tmp:
        results = []
        for i, exe in enumerate((stock, selected)):
            probe = build_test_client(exe.resolve().parent, source, Path(tmp) / str(i))
            results.append(subprocess.check_output([probe]))
        first, second = results
        if first != second or b"stop_periods=3" not in first or b"frame " not in first:
            raise ValueError(f"live initialization or frame observation differs: {first[:800]!r} vs {second[:800]!r}")
    print("silenceremove: 16 live initialization, link, buffer and rounding traces matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--native", action="store_true", help="also build the live filter observation programs")
    args = p.parse_args()
    check(args.stock, args.selected)
    if args.native:
        check_live(args.stock, args.selected)
