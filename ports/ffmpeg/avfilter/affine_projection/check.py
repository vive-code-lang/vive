"""Compare aap samples, state across frames and public graph scheduling with FFmpeg."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from avfilter.adaptive.check import compare_cli, graph, samples
from avfilter.audio_mix.qualify import build_driver, run_driver


PROFILES = (("f32le", "fltp", "float"), ("f64le", "dblp", "double"))


def matrix_input(fmt, channels, frames, stream, pattern):
    raw = samples(fmt, channels, frames, stream, False)
    if pattern == "noise":
        return raw
    width, code, quiet = (4, "<f", 0x7fc00000) if fmt == "f32le" else (8, "<d", 0x7ff8000000000000)
    for i in range(frames):
        for ch in range(channels):
            offset = (i * channels + ch) * width
            if pattern == "rank-one" and stream == 0:
                # Repeat a deficient covariance, then resume adaptation with a full-rank signal.
                if i < frames // 3:
                    struct.pack_into(code, raw, offset, 0.)
                elif i < 2 * frames // 3:
                    struct.pack_into(code, raw, offset, (-1) ** i * (ch + 1) / 8)
            if pattern == "payloads" and 13 <= i < 27:
                bits = quiet | (1 + i + (stream << 16) + (ch << 8))
                if (stream + i) % 3 == 0:
                    bits ^= (quiet & -quiet)  # make this payload signalling
                if (stream + ch + i) % 2:
                    bits |= 1 << (8 * width - 1)
                raw[offset:offset + width] = bits.to_bytes(width, "little")
    return raw


def check_cli(builds, tmp):
    exes = [build / "ffmpeg" for build in builds]
    paths = [tmp / "input.pcm", tmp / "desired.pcm"]
    outputs = frames = refused = 0
    for fmt, planar, precision in PROFILES:
        # The projection may exceed the filter order. Non-power-of-two lengths wrap both rings.
        cases = (("i", 1, 1, 3, "payloads", ".125"),
                 ("d", 3, 5, 2, "payloads", "0"),
                 ("o", 7, 3, 3, "noise", ".03125"),
                 ("n", 2, 3, 2, "rank-one", "0"),
                 ("e", 17, 5, 1, "rank-one", ".125"),
                 ("o", 3, 2, 3, "payloads", ".125"),
                 ("n", 5, 3, 2, "payloads", "0"))
        for mode, order, projection, channels, pattern, delta in cases:
            data = [matrix_input(fmt, channels, 67, stream, pattern) for stream in range(2)]
            for path, pcm in zip(paths, data):
                path.write_bytes(pcm)
            opts = f"order={order}:projection={projection}:out_mode={mode}:precision={precision}:mu=.625:delta={delta}"
            program = graph(planar, 7, "aap", opts)
            pcm = compare_cli(exes, fmt, paths, channels, program, fmt, threads=3)
            if len(pcm) != len(data[0]) or (mode in ("i", "d") and pcm != data[0 if mode == "i" else 1]):
                raise ValueError(f"unexpected {mode} samples: {opts}")
            crc = compare_cli(exes, fmt, paths, channels, program, "framecrc", threads=3)
            frames += sum(line.startswith(b"0,") for line in crc.splitlines())
            outputs += 2

        data = [matrix_input(fmt, 2, 113, stream, "noise") for stream in range(2)]
        for path, pcm in zip(paths, data):
            path.write_bytes(pcm)
        opts = "order=7:projection=3:mu=.375:delta=.125:out_mode=e"
        def render(options, command=""):
            return compare_cli(exes, fmt, paths, 2, graph(planar, 8, "aap", options, command), fmt)

        adapted = render(opts)
        bypass = render(opts + ":enable='not(between(n,2,4))'")
        stride = len(data[0]) // 113 * 8
        if bypass != adapted[:2*stride] + data[0][2*stride:5*stride] + adapted[5*stride:]:
            raise ValueError("aap timeline must update filter history during bypass")
        cmd = ",asendcmd=c='0.0004 aap mu 0;0.0009 aap delta 0.75;0.0011 aap mu 1;0.0016 aap out_mode d'"
        changed = render(opts, cmd)
        if changed == adapted or changed[-stride:] != data[1][-stride:]:
            raise ValueError("aap runtime commands failed to change the public output")
        outputs += 3

        packed = planar[:-1]
        for source_fmt, required in ((packed, precision), (planar, "float" if precision == "double" else "double")):
            program = (f"[0:a]aresample=osf={source_fmt}[l];[1:a]aresample=osf={source_fmt}[r];"
                       f"[l][r]aap=precision={required},aresample=osf={packed}[out]")
            compare_cli(exes, fmt, paths, 2, program, fmt, valid=False, auto=False)
            refused += 1
    print(f"{outputs} identical aap PCM/FRAMECRC outputs, {frames} frame records, {refused} matching refusals")


def check_public(builds, tmp):
    cases = [("aap", planar, channels, f"order={order}:projection={p}:out_mode={mode}:mu={mu}:delta={delta}",
              0, cpu, rounding, left, right)
             for _, planar, _ in PROFILES for cpu in ("native", "scalar")
             for rounding in ("near", "up", "down", "zero")
             for order, p, mode, channels, mu, delta, left, right in (
                 (1, 1, "e", 1, 0, 0, "41:3", "52:7"),
                 (2, 3, "o", 3, 1, 0, "63:5", "45:8"),
                 (7, 4, "e", 2, .625, .125, "59:7", "59:11"),
                 (17, 2, "n", 2, .25, .0625, "52:8", "61:1"),
                 (3, 1, "i", 2, .25, .25, "0:7", "17:4"),
                 (3, 1, "d", 2, .25, .25, "17:4", "0:7"))]
    reference, observed = (run_driver(build_driver(build, tmp / (build.name + "-api")), cases) for build in builds)
    for case, expected, actual in zip(cases, reference, observed):
        if expected != actual:
            (tmp / "stock.trace").write_bytes(expected)
            (tmp / "vive.trace").write_bytes(actual)
            raise ValueError(f"aap frame schedule or PCM differs: {case}")
    print(f"{len(cases)} identical aap public frame, sample and EOF traces")


def check_frames(builds, tmp):
    traces = []
    for build in builds:
        exe = build_driver(build, tmp / (build.name + "-frames"), "../affine_projection/check_graph.c")
        traces.append(subprocess.check_output([exe]).splitlines())
    for expected, actual in zip(*traces, strict=True):
        if expected != actual:
            raise ValueError(f"retained-frame or FP result differs\nstock {expected.decode()}\nVive  {actual.decode()}")
    print(f"{len(traces[0])} identical status, metadata, ownership and PCM observations")


def check(stock, selected, tmp):
    tmp = tmp.resolve()
    tmp.mkdir(parents=True, exist_ok=True)
    builds = stock.resolve(), selected.resolve()
    check_cli(builds, tmp)
    check_public(builds, tmp)
    check_frames(builds, tmp)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.out:
        check(args.stock, args.selected, args.out)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(args.stock, args.selected, Path(tmp))
