"""Compare normalized adaptive filters in two registered FFmpeg builds."""
import argparse
from pathlib import Path
import random
import struct
import tempfile

from avfilter.audio_mix.qualify import build_driver, run_driver
from avfilter.pcm_graph import render_pcm_graph

PROFILES = (("anlms", "f32le", "fltp"), ("anlmf", "f32le", "fltp"), ("anlmf", "f64le", "dblp"))


def samples(fmt, channels, length, stream, special):
    rng = random.Random(4720 + stream)
    width = 4 if fmt == "f32le" else 8
    result = bytearray()
    for sample in range(length):
        for channel in range(channels):
            value = rng.uniform(-.25, .25)
            if special and sample >= length - 12:
                mask = (1 << (width * 8 - 1)) if (stream + channel) & 1 else 0
                infinity = 0x7f800000 if width == 4 else 0x7ff0000000000000
                quiet = 0x400000 if width == 4 else 0x8000000000000
                nan = infinity | mask | (16 * stream + channel + 1)
                bits = (0, mask, mask | 1, infinity | mask, nan | quiet)[(sample + stream) % 5]
                if sample == length - 8:
                    bits = nan if stream else nan | quiet
                result.extend(bits.to_bytes(width, "little"))
            else:
                result.extend(struct.pack("<f" if width == 4 else "<d", value))
    return result


def graph(planar, size, name, options, command=""):
    branches = [f"[{i}:a]aformat=sample_fmts={planar},asetnsamples=n={size}:p=0{command if i == 0 else ''}[i{i}]"
                for i in (0, 1)]
    return ";".join([*branches, f"[i0][i1]{name}={options}[out]"])


def compare_cli(exes, fmt, paths, channels, program, mux, *, valid=True, auto=True, threads=1):
    stock, candidate = (render_pcm_graph(exe, fmt, paths, channels, program, mux, threads, auto=auto) for exe in exes)
    if valid:
        for result in (stock, candidate):
            if result.returncode:
                raise RuntimeError(f"{program}: {result.stderr.decode()}")
        if not stock.stdout:
            raise ValueError(f"{program}: empty output")
    elif stock.returncode == 0 or candidate.returncode != stock.returncode or stock.stdout or candidate.stdout:
        raise ValueError(f"{program}: different refusal ({stock.returncode}, {candidate.returncode})")
    if stock.stdout != candidate.stdout:
        at = next((i for i, (a, b) in enumerate(zip(stock.stdout, candidate.stdout)) if a != b),
                  min(len(stock.stdout), len(candidate.stdout)))
        raise ValueError(f"{program}: {mux} differs at byte {at}")
    return stock.stdout


def check_cli(builds, tmp):
    exes = [build / "ffmpeg" for build in builds]
    count = records = refused = 0
    paths = [tmp / "source.pcm", tmp / "desired.pcm"]
    for name, fmt, planar in PROFILES:
        for mode, order, chans in (("i", 1, 2), ("d", 3, 3), ("o", 15, 2), ("n", 16, 10), ("e", 33, 1)):
            data = [samples(fmt, chans, 127, i, mode in "ide") for i in (0, 1)]
            for path, pcm in zip(paths, data):
                path.write_bytes(pcm)
            precision = "double" if fmt == "f64le" or name == "anlms" else "float"
            opts = f"order={order}:out_mode={mode}:precision={precision}:mu=0.625:eps=0.25:leakage=0.0625"
            program = graph(planar, 11, name, opts)
            raw = compare_cli(exes, fmt, paths, chans, program, fmt, threads=3)
            if len(raw) != len(data[0]) or (mode == "i" and raw != data[0]) or (mode == "d" and raw != data[1]):
                raise ValueError(f"{program}: unexpected forwarded samples")
            crc = compare_cli(exes, fmt, paths, chans, program, "framecrc", threads=3)
            records += sum(line.startswith(b"0,") for line in crc.splitlines())
            count += 2

        pcm = [samples(fmt, 2, 125, i, False) for i in (0, 1)]
        for path, data in zip(paths, pcm):
            path.write_bytes(data)
        opts = "order=17:out_mode=o"
        raw = compare_cli(exes, fmt, paths, 2, graph(planar, 8, name, opts), fmt)
        bypass = compare_cli(exes, fmt, paths, 2, graph(planar, 8, name, opts + ":enable='not(between(n,2,4))'"), fmt)
        stride = 8 * 2 * (4 if fmt == "f32le" else 8)
        if bypass != raw[:2 * stride] + pcm[0][2 * stride:5 * stride] + raw[5 * stride:]:
            raise ValueError(f"{name}: disabled frames did not advance adaptation history")
        commands = f",asendcmd=c='0.0004 {name} mu 0.25;0.0009 {name} out_mode d;0.0015 {name} out_mode e'"
        changed = compare_cli(exes, fmt, paths, 2, graph(planar, 8, name, opts, commands), fmt)
        if changed == raw:
            raise ValueError(f"{name}: runtime parameter change did not affect samples")
        count += 3
        compare_cli(exes, fmt, paths, 2, graph(planar, 8, name, "order=0"), fmt, valid=False)
        refused += 1

    # Force actual incompatible planar types on each side of the filter.
    for name, planar, opt, fmt in (("anlms", "dblp", "auto", "f64le"),
                                   ("anlmf", "dblp", "float", "f64le"),
                                   ("anlmf", "fltp", "double", "f32le")):
        for i, path in enumerate(paths):
            path.write_bytes(samples(fmt, 2, 19, i, False))
        packed = planar[:-1]
        program = (f"[0:a]aresample=osf={planar}[l];[1:a]aresample=osf={planar}[r];"
                   f"[l][r]{name}=precision={opt},aresample=osf={packed}[out]")
        compare_cli(exes, fmt, paths, 2, program, fmt, valid=False, auto=False)
        refused += 1
    print(f"{count} identical PCM/FRAMECRC outputs, {records} frame records, {refused} matching refusals")


def check_public(builds, tmp):
    cases = [(name, planar, 2, f"order={order}:out_mode={mode}", 0, cpu, rounding, *parts)
             for name, _, planar in PROFILES for cpu in ("native", "scalar")
             for rounding in ("near", "up", "down", "zero")
             for order, mode, parts in ((1, "e", ("49:3", "59:7")), (17, "o", ("91:8", "73:5")),
                                         (32, "n", ("81:11", "81:7")), (31, "d", ("0:3", "11:5")))]
    expected, actual = (run_driver(build_driver(build, tmp / (build.name + "-api")), cases) for build in builds)
    for scenario, a, b in zip(cases, expected, actual):
        if a != b:
            (tmp / "stock.trace").write_bytes(a)
            (tmp / "vive.trace").write_bytes(b)
            raise ValueError(f"frame schedule or PCM differs for {scenario}")
    print(f"{len(cases)} identical public frame, sample and EOF traces")


def check(stock, selected, tmp):
    builds = (stock.resolve(), selected.resolve())
    tmp.mkdir(parents=True, exist_ok=True)
    check_cli(builds, tmp)
    check_public(builds, tmp)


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
