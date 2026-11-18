"""Compare the registered volume filter's public CLI and libavfilter behavior."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from y4m_build import ffmpeg_link


def signal(fmt, channels, *, order):
    if fmt == "u8":
        width, values = 1, [0, 1, 126, 127, 128, 129, 130, 254, 255]
    elif fmt.startswith("s"):
        width = int(fmt[1:]) // 8
        limit = 1 << (width * 8 - 1)
        values = [limit, limit + 1, limit - 1, limit - 2, 0, 1, 2, 127, 128, 257, 2 * limit - 3, 2 * limit - 1]
    else:
        width, mantissa = (4, 23) if fmt == "flt" else (8, 52)
        sign = 1 << (width * 8 - 1)
        inf = sign - (1 << mantissa)
        one = ((inf >> mantissa) // 2) << mantissa
        values = [0, sign, 1, sign + 1, 1 << mantissa, one - 1, one, one + 1, sign | one,
                  inf - 1, inf, sign | inf, inf | (1 << (mantissa - 1)) | 19, sign | inf | 7]
    return b"".join(values[i % len(values)].to_bytes(width, order) for i in range(7 * 17 * channels))


def build_probe(builds, mode, temp):
    build = builds / mode
    exe = temp / ("volume-api-" + mode)
    link = ffmpeg_link(build)
    link[link.index("ffmpeg_g")] = str(exe)
    link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    pos = link.index("-o")
    link[pos:pos] = ["-I" + str(build), "-I" + str(builds / ("src-" + mode)), str(HERE / "qualify.c")]
    subprocess.run(link, cwd=build, check=True)
    return exe


def paired(programs, args, data, case, *, refusal=False):
    runs = [subprocess.run([exe, *args], input=data, capture_output=True) for exe in programs]
    for run in runs:
        if run.returncode < 0 or (run.returncode == 0) == refusal:
            raise RuntimeError(f"{case}: {run.args[0]} exited {run.returncode}\n{run.stderr.decode(errors='replace')}")
    stock, vive = runs
    if stock.returncode != vive.returncode or stock.stdout != vive.stdout:
        offset = next((i for i, (a, b) in enumerate(zip(stock.stdout, vive.stdout)) if a != b),
                      min(len(stock.stdout), len(vive.stdout)))
        raise ValueError(f"{case}: stock and Vive differ at output byte {offset}, "
                         f"exit codes {stock.returncode}/{vive.returncode}, "
                         f"stock={stock.stdout[offset:offset + 24]!r}, vive={vive.stdout[offset:offset + 24]!r}")
    return stock.stdout


def compare_cli(programs):
    pairs = refusals = 0
    for fmt, raw in (("u8", "u8"), ("s16", "s16le"), ("s32", "s32le"), ("flt", "f32le"), ("dbl", "f64le")):
        precision = {"flt": "float", "dbl": "double"}.get(fmt, "fixed")
        data = signal(fmt, 2, order="little")
        args = ["-nostdin", "-v", "error", "-f", raw, "-ar", "48000", "-ac", "2", "-i", "pipe:0",
                "-filter_threads", "1", "-af"]
        for layout in (fmt, fmt + "p"):
            graph = (f"aformat=sample_fmts={layout},asetnsamples=n=17:p=0,"
                     f"volume=n+1.5:eval=frame:precision={precision}:enable='not(between(n,2,3))'")
            for mux in (raw, "framecrc"):
                out = paired(programs, [*args, graph, "-c:a", "pcm_" + raw, "-f", mux, "pipe:1"],
                             data, f"CLI {layout} {mux}")
                if mux == "framecrc":
                    if sum(line.startswith(b"0,") for line in out.splitlines()) != 7:
                        raise ValueError(f"{layout}: missing output frame")
                elif len(out) != len(data) or out == data:
                    raise ValueError(f"{layout}: expected one scaled output sample per input sample")
                pairs += 1
        graph = f"volume=NaN:eval=once:precision={precision}"
        paired(programs, [*args, graph, "-c:a", "pcm_" + raw, "-f", raw, "pipe:1"],
               data, f"CLI {fmt} rejects NaN at setup", refusal=True)
        refusals += 1
    return pairs, refusals


def compare_api(programs):
    pairs = frames = refused = 0
    for fmt in ("u8", "s16", "s32", "flt", "dbl"):
        precision = {"flt": "float", "dbl": "double"}.get(fmt, "fixed")
        large = {"u8": "16777217/256", "s16": "16777217/256", "s32": "65537/256"}.get(fmt, "-1.75")
        cases = [(large, "plain"), ("0", "plain"), ("1", "plain"), ("Inf", "plain"),
                 ("NaN:eval=frame", "plain"), ("0.75", "commands"),
                 ("n+1.5:eval=frame", "commands"),
                 ("if(isnan(nb_consumed_samples),2,3)+if(isnan(startt),4,5)+t:eval=frame", "plain")]
        for mode in ("drop", "ignore", "album", "track"):
            for noclip in ((0, 1) if mode in ("album", "track") else (1,)):
                cases.append((f"1.5:replaygain={mode}:replaygain_preamp=3:replaygain_noclip={noclip}", "replay"))
        # A zero-dB ReplayGain sets Q8 to 256. A subsequent floating-point
        # expression can change the gain while FFmpeg's Q8 bypass still applies.
        cases.append(("n+1.5:eval=frame:replaygain=track:replaygain_preamp=0", "replay"))
        for layout, channels in ((fmt, 2), (fmt + "p", 10)):
            data = signal(fmt, channels, order=sys.byteorder)
            for volume, scenario in cases:
                opts = f"precision={precision}:volume={volume}"
                out = paired(programs, [layout, str(channels), opts, scenario], data, f"API {layout} {opts}")
                rows = [line for line in out.splitlines() if line.startswith(b"frame ")]
                if len(rows) != 7 or any(b" volume reuse=" not in row for row in rows):
                    raise ValueError(f"{layout} {opts}: missing frame or metadata")
                if scenario == "replay":
                    found = sum(b"replay=- " not in row for row in rows)
                    if found != (5 if "replaygain=ignore" in opts else 0):
                        raise ValueError(f"{layout} {opts}: unexpected ReplayGain side data")
                if scenario == "commands":
                    codes = [int(line.split()[1]) for line in out.splitlines() if line.startswith(b"command ")]
                    if len(codes) != 5 or codes[1] >= 0 or codes[0] or codes[-1]:
                        raise ValueError(f"{layout} {opts}: unexpected command responses {codes}")
                frames += len(rows)
                pairs += 1
        other = "fixed" if precision != "fixed" else "float"
        paired(programs, [fmt, "2", f"volume=1:precision={other}", "plain"], signal(fmt, 2, order=sys.byteorder),
               f"API {fmt} rejects {other} precision without autoconversion", refusal=True)
        refused += 1
    return pairs, frames, refused


def s32_expected(sample, gain, kernel, rounding):
    product = sample * gain
    floor, fraction = divmod(product, 256)
    low, high = -(1 << 31), (1 << 31) - 1
    if kernel == "atom":
        rounded = ((abs(product) + 128) // 256) * (-1 if product < 0 else 1)
        low = -high
    elif kernel == "scalar":
        rounded = floor + (fraction >= 128)
    elif rounding == "nearest":
        rounded = floor + (fraction > 128 or fraction == 128 and floor & 1)
    elif rounding == "down":
        rounded = floor
    else:
        rounded = floor + (fraction != 0 and (rounding == "up" or product < 0))
    return max(low, min(high, rounded))


def compare_s32(programs):
    available = [subprocess.check_output([exe, "--kernels"], text=True).split() for exe in programs]
    if available[0] != available[1]:
        raise ValueError(f"stock and candidate expose different CPU paths: {available}")
    paths = available[0]
    graphs = 0
    for gain in (384, 320):
        edge = (2**31 - 1) * 256 // gain
        positive = (1, 2, 3, 5, 7, 9, edge - 1, edge, edge + 1, edge + 2, 2**31 - 1)
        values = (0, -(2**31), *positive, *(-x for x in positive))
        samples = [values[n % len(values)] for n in range(7 * 17 * 2)]
        layout = struct.Struct(f"={len(samples)}i")
        data = layout.pack(*samples)
        for fmt in ("s32", "s32p"):
            for path in paths:
                for index, mode in enumerate(("nearest", "down", "up", "zero")):
                    case = f"S32 {fmt} Q8={gain} {path} {mode}"
                    trace = paired(programs, [fmt, "2", f"precision=fixed:volume={gain}/256",
                                             "plain", path, str(index)], data, case)
                    if path != "native":
                        output = b"".join(bytes.fromhex(row.rsplit(b" ", 1)[1].decode())
                                          for row in trace.splitlines() if row.startswith(b"frame "))
                        expected = layout.pack(*(s32_expected(x, gain, path, mode) for x in samples))
                        if output != expected:
                            raise ValueError(f"{case}: stock output differs from expected rounding or saturation")
                    graphs += 1
    return graphs, paths



def compare_gain_controls(programs):
    # The first gain crosses the native int32 boundary after the Q8 bias.
    # ReplayGain exercises the expression under the same caller rounding mode.
    cases = (("s16", "precision=fixed:volume=8388607.998046875", "plain"),
             ("s16", "precision=fixed:volume=-8388608.00390625", "plain"),
             ("s16", "precision=fixed:volume=1.501953125", "plain"),
             ("dbl", "precision=double:replaygain=track:replaygain_preamp=3.138:replaygain_noclip=0", "replay"),
             ("flt", "precision=float:replaygain=album:replaygain_preamp=-.33:replaygain_noclip=1", "replay"))
    for fmt, options, scenario in cases:
        data = signal(fmt, 2, order=sys.byteorder)
        for mode in range(4):
            paired(programs, [fmt, "2", options, scenario, "native", str(mode)], data,
                   f"{fmt} {options}, rounding mode {mode}")
    return 4 * len(cases)


def compare_gain_reports(builds):
    import re
    records = re.compile(rb"volume:([^ ]+) volume_dB:([^\s]+)")
    for factor in ("0", ".67", "-.25"):
        args = ["-nostdin", "-v", "verbose", "-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0",
                "-af", f"volume={factor}:precision=fixed", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
        results = [subprocess.run([builds / mode / "ffmpeg", *args], input=b"\0\0" * 5, capture_output=True)
                   for mode in ("stock", "vive")]
        observed = [records.findall(result.stderr) for result in results]
        if any(r.returncode for r in results) or not observed[0] or observed[0] != observed[1]:
            raise ValueError(f"gain {factor}: different volume and dB reports {observed}")
    return 3


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("builds", type=Path, help="directory containing stock, vive and both source trees")
    parser.add_argument("--s32-only", action="store_true", help="run only the CPU dispatch and rounding comparison")
    args = parser.parse_args()
    builds = args.builds.resolve()
    modes = ("stock", "vive")
    with tempfile.TemporaryDirectory() as temp:
        programs = [build_probe(builds, mode, Path(temp)) for mode in modes]
        if not args.s32_only:
            pairs, refusals = compare_cli([builds / mode / "ffmpeg" for mode in modes])
            graphs, frames, format_errors = compare_api(programs)
            print(f"{pairs} matching CLI PCM/FRAMECRC results, {refusals} matched invalid expressions, "
                  f"{graphs} matching registered graphs ({frames} frames), {format_errors} matched format refusals",
                  flush=True)
        if not args.s32_only:
            controls = compare_gain_controls(programs)
            logs = compare_gain_reports(builds)
            print(f"{controls} gain/ReplayGain rounding comparisons, {logs} matching gain reports")
        numeric, paths = compare_s32(programs)
    print(f"{numeric} S32 rounding/saturation comparisons ({', '.join(paths)})")
