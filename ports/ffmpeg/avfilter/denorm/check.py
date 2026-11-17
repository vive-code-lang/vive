"""Compare FFmpeg's registered DC, AC, square and pulse denormal noise generators."""
from pathlib import Path
import argparse
import struct
import subprocess
import tempfile

from avfilter.linked_tests import linked_tests


def pcm(width, channels, samples, *, silence=False):
    word, fp = ("I", "f") if width == 4 else ("Q", "d")
    sign = 1 << (8 * width - 1)
    inf = 0x7f800000 if width == 4 else 0x7ff0000000000000
    quiet = 1 << (22 if width == 4 else 51)
    edge = [sign, 1, sign | 1, inf, sign | inf, inf | quiet | 23, sign | inf | 19]
    data = bytearray()
    for n in range(samples):
        for ch in range(channels):
            k = (n * channels + ch) % 29
            if silence:
                data += bytes(width)
            elif k < len(edge):
                data += struct.pack("<" + word, edge[k])
            else:
                data += struct.pack("<" + fp, ((n * 19 + ch * 7) % 21 - 10) * 1e-19)
    return bytes(data)


def render(exe, width, channels, data, graph, sink):
    fmt = "f32le" if width == 4 else "f64le"
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", "3",
                           "-f", fmt, "-ac", str(channels), "-ar", "48000", "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_" + fmt, "-f", sink, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, candidate):
    outputs = records = 0
    samples = 771
    for width, planar, fmt, fp in ((4, "fltp", "f32le", "f"), (8, "dblp", "f64le", "d")):
        for mode in ("dc", "ac", "square", "pulse"):
            for channels, chunk, level, silence in ((1, 129, -351, True), (6, 77, -451, False)):
                data = pcm(width, channels, samples, silence=silence)
                graph = f"aformat=sample_fmts={planar},asetnsamples=n={chunk}:p=0,adenorm=level={level}:type={mode}"
                for dest in (fmt, "framecrc"):
                    want, got = (render(exe, width, channels, data, graph, dest) for exe in (stock, candidate))
                    for result in (want, got):
                        if result.returncode:
                            raise ValueError(result.stderr.decode())
                    if want.stdout != got.stdout:
                        off = next((n for n, (a, b) in enumerate(zip(want.stdout, got.stdout)) if a != b), None)
                        raise ValueError(f"{fmt}, {graph}, {dest}: mismatch at byte {off}")
                    if dest == "framecrc":
                        rows = [line for line in got.stdout.splitlines() if line.startswith(b"0,")]
                        if len(rows) != (samples + chunk - 1) // chunk:
                            raise ValueError(f"{mode}: wrong number of audio frames")
                        records += len(rows)
                    elif len(got.stdout) != len(data):
                        raise ValueError(f"{mode}: truncated output")
                    elif silence:
                        values = struct.unpack("<" + str(samples) + fp, got.stdout)
                        gain = values[0]
                        if gain <= 0:
                            raise ValueError(f"{mode}: no injected signal")
                        for i, value in enumerate(values):
                            factor = {"dc": 1, "ac": 1 - 2 * (i & 1),
                                      "square": 1 - 2 * ((i >> 8) & 1), "pulse": int(i % 256 == 0)}[mode]
                            if value != gain * factor:
                                raise ValueError(f"{mode}: wrong waveform phase at {i}")
                    outputs += 1
        data = pcm(width, 2, samples, silence=True)
        graph = (f"aformat=sample_fmts={planar},asetnsamples=n=41:p=0,"
                 "asendcmd=c='0.004 adenorm@den type square;0.008 adenorm@den level -90',"
                 "adenorm@den=type=ac:enable='not(between(n,2,4))'")
        runs = [render(exe, width, 2, data, graph, fmt) for exe in (stock, candidate)]
        for run in runs:
            if run.returncode:
                raise ValueError(run.stderr.decode())
        if runs[0].stdout != runs[1].stdout:
            raise ValueError("runtime level, waveform or timeline differs")
        values = struct.unpack("<" + str(samples * 2) + fp, runs[1].stdout)[::2]
        if any(values[82:205]) or max(map(abs, values[-200:])) < 1e-5:
            raise ValueError("timeline bypass or post-command level was not observed")
        outputs += 1
    check_shared(stock, candidate)
    check_rounding(stock, candidate)
    for settings in ("level=-40", "type=5"):
        results = [render(exe, 4, 1, bytes(16), "adenorm=" + settings, "f32le") for exe in (stock, candidate)]
        if not results[0].returncode or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
            raise ValueError("expected matching option refusal for " + settings)
    print(f"adenorm: {outputs} identical channel/FRAMECRC outputs, {records} timing records, "
          "two shared outputs and two matching option refusals")


def check_shared(stock, candidate):
    data = pcm(4, 2, 517)
    graph = "[0:a]aformat=sample_fmts=fltp,asplit[dry][in];[in]adenorm=type=pulse[wet]"
    with tempfile.TemporaryDirectory() as temp:
        outputs = []
        for name, exe in (("stock", stock), ("checked", candidate)):
            dry, wet = (Path(temp) / (name + "-" + kind) for kind in ("dry", "wet"))
            run = subprocess.run([exe, "-v", "error", "-nostdin", "-filter_complex_threads", "3",
                                  "-f", "f32le", "-ar", "48000", "-ac", "2", "-i", "pipe:0",
                                  "-filter_complex", graph, "-map", "[dry]", "-c:a", "pcm_f32le",
                                  "-f", "f32le", dry, "-map", "[wet]", "-c:a", "pcm_f32le",
                                  "-f", "f32le", wet], input=data, capture_output=True)
            if run.returncode:
                raise ValueError(run.stderr.decode())
            if dry.read_bytes() != data:
                raise ValueError("filter altered a shared input")
            outputs.append(wet.read_bytes())
        if outputs[0] != outputs[1] or outputs[1] == data:
            raise ValueError("shared frame output differs")


def check_rounding(stock, candidate):
    payloads = []
    source = Path(__file__).with_name("rounding.c").resolve()
    with tempfile.TemporaryDirectory() as temp:
        for exe in (stock, candidate):
            binary, = linked_tests(exe.resolve().parent, Path(temp), [source])
            payloads.append(subprocess.check_output([binary]))
    if len(payloads[0]) != 4 * 4 * 521 * (4 + 8) or payloads[0] != payloads[1]:
        mismatch = next((i for i, (a, b) in enumerate(zip(*payloads)) if a != b), None)
        raise ValueError(f"denorm floating rounding observations differ at byte {mismatch}")
    print("32 mono planes matched across all host rounding modes, including NaN payloads and frame metadata")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock, args.candidate)
