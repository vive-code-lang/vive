"""Compare registered amerge layouts, packed sample routing and scheduling."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile


PCM = {"u8": "B", "s16le": "h", "s32le": "i", "f32le": "f", "f64le": "d"}


def stream(fmt, index, channels, count):
    def sample(t, c):
        value = (t * 7 + c * 31 + index * 57) % 251
        return value / 128 if fmt.startswith("f") else value
    return [[struct.pack("<" + PCM[fmt], sample(t, c)) for c in range(channels)] for t in range(count)]


def render(exe, opts, graph, fmt, sink):
    return subprocess.run([exe, "-v", "error", "-nostdin", "-filter_complex_threads", "1", "-copyts",
                           *opts, "-filter_complex", graph, "-map", "[out]", "-enc_time_base:a", "filter",
                           "-c:a", "pcm_" + fmt, "-f", sink, "pipe:1"], capture_output=True)


def matrix(stock, selected):
    # The supplied reference permutation is independently determined from the
    # declared channel IDs. FFmpeg's identical PCM encoders preserve bit patterns.
    cases = [
        ("legacy", [("FR", 1), ("FL", 1)], [1, 0]),
        ("legacy", [("FC", 1), ("FR", 1), ("FL", 1)], [2, 1, 0]),
        ("legacy", [("0x8000000000000000", 1), ("FL", 1)], [1, 0]),
        ("legacy", [("stereo", 2), ("stereo", 2)], [0, 1, 2, 3]),
        ("legacy", [("0xffffffff", 32), ("0xffffffff", 32)], list(range(64))),
        ("reset", [("FR", 1), ("FL", 1)], [0, 1]),
        ("normal", [("FL", 1), ("FR", 1)], [0, 1]),
        ("normal", [("FR@one+FL@two", 2), ("FC@three", 1)], [0, 1, 2]),
        ("normal", [("stereo", 2)], [0, 1]),
    ]
    outputs = records = 0
    with tempfile.TemporaryDirectory() as tmp:
        for fmt in PCM:
            for mode, inputs, order in cases:
                opts, sources, graph = [], [], []
                for i, (layout, channels) in enumerate(inputs):
                    samples = stream(fmt, i, channels, (71, 53, 83)[i])
                    sources.append(samples)
                    path = Path(tmp) / f"{i}.pcm"
                    path.write_bytes(b"".join(b"".join(row) for row in samples))
                    opts += ["-f", fmt, "-ar", "48000", "-ch_layout", layout, "-i", path]
                    step = (13, 7, 17)[i]
                    graph.append(f"[{i}:a]asetnsamples=n={step}:p=0,asetpts=PTS+{48 * (i + 1)}[s{i}]")
                pads = "".join(f"[s{i}]" for i in range(len(inputs)))
                graph.append(f"{pads}amerge=inputs={len(inputs)}:layout_mode={mode}[out]")
                expected = bytearray()
                for t in range(min(map(len, sources))):
                    planes = [value for source in sources for value in source[t]]
                    expected.extend(b"".join(planes[index] for index in order))
                for sink in (fmt, "framecrc"):
                    runs = [render(exe, opts, ";".join(graph), fmt, sink) for exe in (stock, selected)]
                    for run in runs:
                        if run.returncode:
                            raise ValueError(f"{fmt} {mode} {inputs}: {run.stderr.decode()}")
                    if runs[0].stdout != runs[1].stdout:
                        raise ValueError(f"{fmt} {mode} {inputs}: different {sink} output")
                    if sink == fmt:
                        if runs[1].stdout != expected:
                            raise ValueError(f"{fmt} {mode} {inputs}: unexpected channel order or EOF length")
                    else:
                        rows = [r for r in runs[1].stdout.splitlines() if r.startswith(b"0,")]
                        if not rows:
                            raise ValueError(f"{fmt} {mode} {inputs}: missing FRAMECRC records")
                        records += len(rows)
                    outputs += 1
        opts = []
        for i, (layout, channels) in enumerate((("0xffffffff", 32), ("0x1ffffffff", 33))):
            path = Path(tmp) / f"large-{i}.pcm"
            path.write_bytes(bytes(channels * 2 * 7))
            opts += ["-f", "s16le", "-ar", "48000", "-ch_layout", layout, "-i", path]
        runs = [render(exe, opts, "[0:a][1:a]amerge[out]", "s16le", "s16le") for exe in (stock, selected)]
        if (not runs[0].returncode or runs[0].returncode != runs[1].returncode or
                any(run.stdout or b"Too many channels (max 64)" not in run.stderr for run in runs)):
            raise ValueError("65-channel layout: expected matching negotiation errors")
    print(f"{outputs} matching PCM/FRAMECRC outputs; {records} timing records; 65-channel refusal {runs[1].returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    opts = parser.parse_args()
    matrix(opts.stock, opts.selected)
