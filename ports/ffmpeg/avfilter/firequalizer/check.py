"""Compare registered firequalizer renders, filter dumps and runtime commands."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avfilter.linked_tests import linked_tests

RATE = 8000
FIRST_PTS = 401
WINDOWS = ("rectangular", "hann", "hamming", "blackman", "nuttall3", "mnuttall3",
           "nuttall", "bnuttall", "bharris", "tukey")
SCALES = ("linlin", "linlog", "loglin", "loglog")


def cases():
    # Analytic controls have a constant or a three-tap FIR response.
    yield "default", 1, 193, 29, {}, "unity"
    yield "empty", 2, 0, 17, {}, "unity"
    yield "minimum-delay", 1, 1, 1, {"delay": 0, "zero_phase": 1}, "unity"
    yield "empty-curve", 1, 8, 8, {"gain": "cubic_interpolate(0/0)", "delay": 0}, "unity"
    yield "cosine", 1, 231, 91, dict(gain="0.75+0.5*cos(2*PI*f/sr)", wfunc="rectangular",
                                      delay=0.001, scale="linlin"), "cosine"
    yield "paired-odd", 3, 121, 37, dict(fft2=1, zero_phase=1, delay=0.001), "unity"
    yield "independent", 10, 67, 23, dict(fft2=1, multi=1, gain="0.5+ch/4",
                                           delay=0.001, scale="linlin"), "channel"
    yield "minimum-unity", 2, 79, 19, dict(min_phase=1, zero_phase=1, fft2=1, delay=0.001), "unity"
    for i, window in enumerate(WINDOWS):
        scale = SCALES[i % len(SCALES)]
        coords = (-2, 2, 4.5, 8) if scale.startswith("log") else (0, 400, 1300, 3600)
        levels = (-9, 2, -6, 1) if scale.endswith("log") else (-0.2, 0.9, 0.4, 1.1)
        entries = ";".join(f"entry({x},{y})" for x, y in zip(coords, levels))
        fn = "cubic_interpolate" if i % 2 else "gain_interpolate"
        opts = dict(wfunc=window, scale=scale, dumpscale=SCALES[(i + 1) % 4],
                    gain=f"{fn}(f)+ch/8", gain_entry=entries, delay=0.000875,
                    accuracy=125, fixed=int(i in (2, 7)), fft2=1, multi=int(i % 3 == 1),
                    min_phase=int(i in (4, 5, 8)), zero_phase=int(i % 2))
        yield window, 3 if i % 2 else 2, 137, (7, 17, 94)[i % 3], opts, "dump"


def render(exe, path, channels, packet, options, destination, *, auto=True, first_frame=False):
    values = ":".join(f"{name}='{value}'" for name, value in options.items())
    equalizer = "firequalizer" + ("=" + values if values else "")
    graph = f"asetnsamples=n={packet}:p=0,asetpts=PTS+{FIRST_PTS},{equalizer}"
    return run_filter(exe, path, channels, graph, destination, auto, first_frame)


def run_filter(exe, path, channels, graph, destination, auto=True, first_frame=False):
    args = [exe, "-nostdin", "-hide_banner", "-v", "error", "-copyts",
            "-filter_threads", "1", "-f", "f32le", "-ar", str(RATE), "-ac", str(channels), "-i", path]
    if not auto:
        args.append("-noauto_conversion_filters")
    if first_frame:
        args += ["-frames:a", "1"]
    return subprocess.run([*args, "-af", graph, "-c:a", "pcm_f32le",
                           "-avoid_negative_ts", "disabled", "-f", destination, "pipe:1"],
                          capture_output=True)


def match(name, a, b):
    if a != b:
        first = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{name}: byte {first} differs, sizes {len(a)}/{len(b)}; "
                         f"{a[first:first + 8].hex()} vs {b[first:first + 8].hex()}")


def dumped_kernels(data, center, count):
    kernels = []
    for ch in range(count):
        start = f"# time[{ch}] (time amplitude)\n".encode()
        section = data.split(start)[1].split(b"\n\n")[0]
        kernels.append([float(line.split()[1]) for line in section.splitlines()])
        if len(kernels[-1]) != 2 * center + 1 or f"# freq[{ch}] ".encode() not in data:
            raise ValueError(f"channel {ch}: incomplete FIR dump")
    return kernels


def check_audio(name, pcm, main, channels, center, kind, opts, dump):
    length = len(main) + 2 * center if main else 0
    rows = list(struct.iter_unpack("<" + "f" * channels, pcm))
    if len(rows) != length:
        raise ValueError(f"{name}: expected {length} samples, got {len(rows)}")
    if kind == "dump":
        kernels = dumped_kernels(dump, center, channels if opts["multi"] else 1)
    elif kind == "cosine":
        kernels = [[0] * (center - 1) + [0.25, 0.75, 0.25]]
    else:
        shift = 0 if opts.get("min_phase") else center
        kernels = [[0] * shift + [0.5 + ch / 4 if kind == "channel" else 1]
                   for ch in range(channels)]
    largest = 0.0
    for i, row in enumerate(rows):
        for ch, actual in enumerate(row):
            h = kernels[ch % len(kernels)]
            ref = math.fsum(main[i-k][ch] * h[k] for k in range(max(0, i + 1 - len(main)),
                                                                 min(i + 1, len(h))))
            err = abs(actual - ref)
            if not err <= 8e-6 * (1 + abs(ref)):
                raise ValueError(f"{name}: sample {i}, channel {ch}: {actual} vs {ref}")
            largest = max(largest, err)
    return length * channels, largest


def check_frames(name, data, pcm, start, channels):
    offset = 0
    count = 0
    for row in data.splitlines():
        if row.startswith(b"#"):
            continue
        _, dts, pts, n, size, crc = row.split(b",")
        n = int(n)
        stride = channels * 4
        payload = pcm[offset * stride:(offset + n) * stride]
        if (int(dts) != start + offset or int(pts) != start + offset or n <= 0
                or len(payload) != n * stride or len(payload) != int(size)
                or zlib.adler32(payload, 0) != int(crc, 16)):
            raise ValueError(f"{name}: inconsistent packet {row!r}")
        offset += n
        count += 1
    if len(pcm) != offset * channels * 4:
        raise ValueError(f"{name}: missing audio packet")
    return count


def check(stock, candidate, work):
    path = work / "input.f32"
    files = [work / "stock.txt", work / "checked.txt"]
    renders = dumps = scalars = frames = 0
    max_error = 0.0
    for name, channels, length, packet, options, kind in cases():
        main = [[((i*i*3 + i*19 + ch*31) % 101 - 50) / 64 for ch in range(channels)] for i in range(length)]
        path.write_bytes(b"".join(struct.pack("<" + "f" * channels, *r) for r in main))
        center = max(1, int(RATE * options.get("delay", 0.01)))
        results = []
        for exe, file in zip((stock, candidate), files):
            file.unlink(missing_ok=True)
            opts = options if kind != "dump" else {**options, "dumpfile": file}
            pair = [render(exe, path, channels, packet, opts, fmt) for fmt in ("f32le", "framecrc")]
            for run in pair:
                if run.returncode:
                    raise ValueError(f"{name}: {exe} exited {run.returncode}: {run.stderr.decode()}")
            results.append([x.stdout for x in pair])
        pcm, crc = results[0]
        match(name + " PCM", pcm, results[1][0])
        match(name + " framecrc", crc, results[1][1])
        dump = None
        if kind == "dump":
            dump = files[0].read_bytes()
            match(name + " dump", dump, files[1].read_bytes())
            dumps += 1
        n, error = check_audio(name, pcm, main, channels, center, kind, options, dump)
        scalars += n
        max_error = max(max_error, error)
        shift = center if options.get("zero_phase") and not options.get("min_phase") else 0
        frames += check_frames(name, crc, pcm, FIRST_PTS - shift, channels)
        renders += 2

    path.write_bytes(struct.pack("<8f", *range(8)))
    def table(size):
        return {"gain_entry": f"st(0,0);while(lt(ld(0),{size}),entry(st(0,ld(0)+1),0))"}

    # Adjacent impulse lengths for the 65,536-point linear and 16,384-point
    # minimum-phase FFTs, and adjacent binary64 values for analysis accuracy.
    resolution = RATE / 65536
    limits = (({"delay": 21845 / RATE}, {"delay": 21846 / RATE}),
              ({"delay": 5461 / RATE, "min_phase": 1}, {"delay": 5462 / RATE, "min_phase": 1}),
              ({"accuracy": resolution}, {"accuracy": math.nextafter(resolution, 0)}))
    for accepted, _ in limits:
        a, b = [render(exe, path, 1, 8, accepted, "f32le", first_frame=True) for exe in (stock, candidate)]
        a.check_returncode()
        b.check_returncode()
        match(str(accepted), a.stdout, b.stdout)
        if len(a.stdout) != 8 * 4:
            raise ValueError(f"{accepted}: missing first output frame")
    bad = ({"gain": "unknown(f)"}, {"gain": "0/0"}, {"gain_entry": "entry(1,1);entry(1,2)"},
           {"gain_entry": "entry(0/0,1)"}, table(4097), *(refused for _, refused in limits))
    for opts, auto in [(o, True) for o in bad] + [({}, False)]:
        a, b = [render(exe, path, 1, 8, opts, "f32le", auto=auto) for exe in (stock, candidate)]
        if a.returncode <= 0 or a.returncode != b.returncode or a.stdout != b.stdout:
            raise ValueError(f"{opts}: expected matching refusals, got {a.returncode}/{b.returncode}")
    # Opening an unavailable dump is nonfatal and cannot affect the output.
    absent = {"dumpfile": work / "missing" / "response.txt"}
    clean = render(stock, path, 1, 8, {}, "f32le")
    clean.check_returncode()
    for exe in (stock, candidate):
        for name, options in (("unavailable dump", absent), ("full gain table", table(4096))):
            run = render(exe, path, 1, 8, options, "f32le")
            run.check_returncode()
            match(name, clean.stdout, run.stdout)

    # An invalid scheduled update between two valid ones must leave the
    # previous gain active until the next command arrives.
    path.write_bytes(struct.pack("<96f", *(float(i % 8 == 2) for i in range(96))))
    graph = ("asetnsamples=n=8:p=0,asendcmd=c='0.003 firequalizer@eq gain 0.5;"
             "0.005 firequalizer@eq gain 0/0;0.007 firequalizer@eq gain 0.25',"
             "firequalizer@eq=delay=0:accuracy=1000:scale=linlin:gain=1")
    a, b = [run_filter(exe, path, 1, graph, "f32le") for exe in (stock, candidate)]
    a.check_returncode()
    b.check_returncode()
    match("scheduled commands", a.stdout, b.stdout)
    actual = struct.unpack("<98f", a.stdout)
    for i, value in enumerate(actual):
        gain = 1 if i < 24 else 0.5 if i < 56 else 0.25
        error = abs(value - (gain if i % 8 == 3 else 0))
        if not error < 3e-6:
            raise ValueError(f"scheduled gain at sample {i}: {value}")
        max_error = max(max_error, error)
    scalars += len(actual)
    renders += 1

    events, responses = [], []
    for exe in (stock, candidate):
        client, = linked_tests(exe.resolve().parent, work, [HERE / "tests/commands.c"])
        observed = subprocess.check_output([client])
        published, rejected = work / "published.txt", work / "rejected.txt"
        events.append(observed + subprocess.check_output([client, published, rejected]))
        responses.append((published.read_bytes(), rejected.read_bytes()))
    match("commands, copy-on-write and EOF", *events)
    for phase, a, b in zip(("published", "rejected"), *responses):
        match(phase + " response", a, b)
        # A failed second channel leaves just the first channel in the dump.
        channels, gain = (2, 0.25) if phase == "published" else (1, 3.0)
        if a.count(b"# time[") != channels or any(abs(sum(h) - gain) > 3e-6
                                                   for h in dumped_kernels(a, 9, channels)):
            raise ValueError(f"wrong response after {phase} gain command")
    print(f"{renders} PCM/FRAMECRC outputs, {frames} timed packets, {dumps} FIR dumps, "
          f"{scalars} direct-convolution samples (max error {max_error:.3g}), "
          f"three transform limits, {len(bad) + 1} refusals, {len(events[0].splitlines())} API events")


def checked_edges(stock, candidate, work):
    # Stock aborts in bsearch for a NaN query on a single cubic knot.
    # The two-knot spelling reaches its ordinary nonfinite-kernel refusal.
    path = work / "nan-query.f32"
    path.write_bytes(struct.pack("<f", 1))
    opts = {"gain": "cubic_interpolate(0/0)", "gain_entry": "entry(0,1)"}
    safe = {**opts, "gain_entry": "entry(0,1);entry(1,2)"}
    a, b = [render(exe, path, 1, 1, params, "f32le")
            for exe, params in ((stock, safe), (candidate, opts))]
    if a.returncode <= 0 or (a.returncode, a.stdout) != (b.returncode, b.stdout):
        raise ValueError(f"singleton cubic NaN refusal: stock two knots {a.returncode}, checked {b.returncode}")
    # Doubling an exactly representable center of 2^30 overflows stock's FIR
    # length. Its ordinary excessive-delay case supplies the expected error.
    normal = render(stock, path, 1, 1, {"delay": 4, "accuracy": 500}, "f32le")
    overflow = render(candidate, path, 1, 1, {"delay": 134217.728, "accuracy": 500}, "f32le")
    if normal.returncode <= 0 or (normal.returncode, normal.stdout) != (overflow.returncode, overflow.stdout):
        raise ValueError(f"FIR length overflow: expected {normal.returncode}, got {overflow.returncode}")
    # Native conversion of the maximum public delay can produce a three-tap
    # filter or a rejected kernel, depending on the build target.
    a, b = [render(exe, path, 1, 1, {"delay": 1e10, "accuracy": 500}, "f32le")
            for exe in (stock, candidate)]
    if a.returncode < 0 or (a.returncode, a.stdout) != (b.returncode, b.stdout):
        raise ValueError(f"maximum native delay differs: exits {a.returncode}/{b.returncode}")
    print(f"Singleton cubic NaN and overflowing FIR length refused; maximum native delay exit {a.returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.stock, args.candidate, Path(directory))
        checked_edges(args.stock, args.candidate, Path(directory))
