"""Compare registered AFIR audio, frame timing and IR changes with stock FFmpeg."""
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
FORMATS = {"float": ("f32le", "f"), "double": ("f64le", "d")}


def signal(length, channels):
    return [[((i * 19 + i * i * 3 + ch * 29) % 97 - 48) / 64 for ch in range(channels)]
            for i in range(length)]


def impulse(length, channels):
    return [[((i * 7 + i * i + ch * 11) % 19 - 8) / (256 * (1 + ch)) +
             ((1 + ch) / 2 if i == 0 else 0) for ch in range(channels)]
            for i in range(length)]


def pack(rows, code):
    return b"".join(struct.pack("<" + code * len(row), *row) for row in rows)


def unpack(data, code, channels):
    return list(struct.iter_unpack("<" + code * channels, data))


def direct_convolution(main, coefficients, settings):
    """Unpartitioned time-domain convolution in Python binary64."""
    irs = list(zip(*coefficients))
    norm = float(settings.get("irnorm", -1))
    if norm < 0:
        gains = [1.0] * len(irs)
    elif norm == 0:
        gains = [1 / math.fsum(h) for h in irs]
    else:
        gains = [math.fsum(abs(x) ** norm for x in h) ** (-1 / norm) for h in irs]
    if settings.get("irlink", 1):
        gains = [min(gains)] * len(irs)
    size = max(1, int(len(coefficients) * settings.get("length", 1)))
    level = settings.get("dry", 1) * settings.get("wet", 1) * settings.get("irgain", 1)
    expected = []
    for i, row in enumerate(main):
        for ch in range(len(row)):
            ir = ch if len(irs) > 1 else 0
            expected.append(level * gains[ir] * math.fsum(
                main[i - k][ch] * irs[ir][k] for k in range(min(i + 1, size))))
    return expected


def render(exe, graph, files, fmt, destination, *, auto=True, limit=None):
    args = [exe, "-nostdin", "-hide_banner", "-v", "error", "-copyts",
            "-filter_complex_threads", "3"]
    if not auto:
        args += ["-noauto_conversion_filters"]
    for path, channels in files:
        args += ["-f", fmt, "-ar", str(RATE), "-ac", str(channels), "-i", path]
    args += ["-filter_complex", graph, "-map", "[out]", "-c:a", "pcm_" + fmt]
    if limit is not None:
        args += ["-frames:a", str(limit)]
    return subprocess.run([*args, "-f", destination, "pipe:1"], capture_output=True)


def compare(a, b, graph, mode):
    for run in (a, b):
        if run.returncode:
            raise ValueError(f"{graph}: {mode} exit {run.returncode}: {run.stderr.decode()}")
    if a.stdout != b.stdout:
        at = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                  min(len(a.stdout), len(b.stdout)))
        size = {"f32le": 4, "f64le": 8}.get(mode, 1)
        start = at - at % size
        raise ValueError(f"{graph}: {mode} differs at byte {at}, "
                         f"{a.stdout[start:start+size].hex()} vs {b.stdout[start:start+size].hex()}, "
                         f"sizes {len(a.stdout)}/{len(b.stdout)}")
    return a.stdout


def frame_records(result, pcm, graph, channels, width, quantum, length):
    result.check_returncode()
    stride = channels * width
    at = 0
    headers, count = [], 0
    for line in result.stdout.splitlines():
        if line.startswith(b"#"):
            headers.append(line)
            continue
        _, dts, pts, duration, size, checksum = line.split(b",")
        n = int(duration)
        payload = pcm[at * stride:(at + n) * stride]
        if (n <= 0 or int(dts) != at + 23 or int(pts) != at + 23 or
                int(size) != n * stride or len(payload) != int(size) or
                int(checksum, 16) != zlib.adler32(payload, 0) or
                (at + n != length and n % quantum)):
            raise ValueError(f"{graph}: unexpected frame or checksum at sample {at}: {line!r}")
        at += n
        count += 1
    if at != length:
        raise ValueError(f"{graph}: short or padded output at EOF, expected {length}, got {at}")
    return headers, count


def cases():
    # Non-power-of-two hints, partial first/last quanta, more than one partition
    # of the largest size, independent channels and a single IR broadcast to all.
    yield "empty-primary", "float", 1, 1, 0, 17, 8, 16, {}
    yield "unit", "float", 1, 1, 3, 1, 8, 8, {}
    yield "single-quantum", "double", 1, 1, 1, 13, 16, 64, {}
    yield "two-point", "float", 1, 1, 23, 9, 2, 8, {}
    yield "four-point", "double", 2, 2, 53, 21, 4, 16, {}
    yield "uneven", "float", 1, 1, 137, 69, 8, 32, {"dry": 0.5, "wet": 1.75}
    yield "broadcast", "double", 6, 1, 123, 83, 8, 16, {"irfmt": "mono"}
    yield "independent", "float", 2, 2, 177, 52, 16, 64, {"irnorm": 2, "irlink": 0}
    yield "linked", "double", 2, 2, 129, 33, 8, 32, {"irnorm": 0, "irlink": 1}
    yield "fractional", "float", 2, 2, 163, 59, 17, 31, {"irnorm": 0.5, "length": 0.625, "irgain": 0.75}
    yield "norm-one", "double", 2, 2, 119, 37, 16, 8, {"irnorm": 1, "irlink": 0, "length": 0.75}
    yield "first-tap-only", "float", 10, 1, 41, 19, 8, 32, {"length": 0, "irfmt": "mono"}
    yield "promote", "float", 2, 2, 99, 45, 8, 32, {"precision": "double", "irnorm": 1.5}
    yield "demote", "double", 2, 2, 99, 45, 8, 32, {"precision": "float", "irnorm": 1.5}
    yield "auto", "double", 2, 2, 271, 139, 16, 32, {"precision": "auto", "irnorm": 1}
    yield "default-quantum", "float", 1, 1, 65, 17, 8192, 8192, {}
    for name, precision, source in (
            ("hilbert", "float", "hilbert=t=31:w=parzen:n=7:r=8000"),
            ("fractional-delay", "double", "afdelaysrc=d=1.25:t=19:n=7:r=8000:c=mono"),
            ("frequency-response", "float", "afirsrc=t=31:f=0 0.5 1:m=1 0.5 0:p=0 0.2 0:n=7:r=8000")):
        yield name, precision, 2, 1, 117, source, 8, 32, {"irfmt": "mono"}


def check(stock, candidate, work):
    outputs = records = scalars = regrouped = 0
    maxima = dict.fromkeys(FORMATS, 0.0)
    for name, precision, channels, ir_channels, length, taps, minp, maxp, extra in cases():
        fmt, code = FORMATS[precision]
        main = signal(length, channels)
        main_path, ir_path = work / "main.raw", work / "impulse.raw"
        main_path.write_bytes(pack(main, code))
        files = [(main_path, channels)]
        if isinstance(taps, str):
            a, b = (render(exe, taps + "[out]", [], fmt, fmt) for exe in (stock, candidate))
            coefficients = unpack(compare(a, b, taps, fmt), code, ir_channels)
            ir_graph = taps + "[ir]"
        else:
            coefficients = impulse(taps, ir_channels)
            ir_path.write_bytes(pack(coefficients, code))
            files.append((ir_path, ir_channels))
            ir_graph = "[1:a]asetnsamples=n=5:p=0[ir]"
        settings = {"minp": minp, "maxp": maxp, "precision": precision, "irnorm": -1, **extra}
        options = ":".join(f"{k}={v}" for k, v in settings.items())
        graph = f"[0:a]asetnsamples=n=11:p=0,asetpts=PTS+23[main];{ir_graph};[main][ir]afir={options}[out]"
        reference = direct_convolution(main, coefficients, settings)
        a, b = (render(exe, graph, files, fmt, fmt) for exe in (stock, candidate))
        pcm = compare(a, b, graph, fmt)
        actual = [value for (value,) in struct.iter_unpack("<" + code, pcm)]
        if len(actual) != len(reference):
            raise ValueError(f"{name}: expected {len(reference)} output samples, got {len(actual)}")
        # The FFT and direct sum accumulate in different orders.
        accuracy = "float" if "float" in (precision, settings["precision"]) else "double"
        tol = 6e-6 if accuracy == "float" else 8e-13
        for i, (x, y) in enumerate(zip(actual, reference)):
            error = abs(x - y)
            if not error <= tol * (1 + abs(y)):
                raise ValueError(f"{name}: direct convolution scalar {i}: {x} vs {y}")
            maxima[accuracy] = max(maxima[accuracy], error)
        scalars += len(actual)

        # Demuxers can enqueue multiple input frames before AFIR runs.
        # Verify each native packet against the agreed PCM and clock. The
        # linked client compares exact AFIR boundaries for fixed arrivals.
        a, b = (render(exe, graph, files, fmt, "framecrc") for exe in (stock, candidate))
        quantum = 1 << (minp.bit_length() - 1)
        frame_args = pcm, graph, channels, struct.calcsize(code), quantum, length
        headers_a, _ = frame_records(a, *frame_args)
        headers_b, count = frame_records(b, *frame_args)
        if headers_a != headers_b:
            raise ValueError(f"{name}: frame stream metadata differs")
        records += count
        regrouped += a.stdout != b.stdout
        outputs += 2

    # Infinite gain on a silent or DC-cancelling impulse produces NaNs.
    # Native instruction selection can change their sign and payload.
    nan_differences = 0
    for precision, values, norm in (("float", [0] * 13, 1), ("double", [0] * 13, 1),
                                    ("float", [0.5, -0.5], 0), ("double", [0.5, -0.5], 0)):
        fmt, code = FORMATS[precision]
        main_path, ir_path = work / "main.raw", work / "impulse.raw"
        main_path.write_bytes(pack([[1]] * 23, code))
        ir_path.write_bytes(pack([[h] for h in values], code))
        graph = f"[0:a][1:a]afir=precision={precision}:minp=8:maxp=16:irnorm={norm}[out]"
        a, b = (render(exe, graph, [(main_path, 1), (ir_path, 1)], fmt, fmt)
                for exe in (stock, candidate))
        for run in (a, b):
            run.check_returncode()
            samples = unpack(run.stdout, code, 1)
            if len(samples) != 23 or not all(math.isnan(x) for (x,) in samples):
                raise ValueError(f"{graph}: expected 23 NaN samples from {run.args[0]}")
        word = "<I" if code == "f" else "<Q"
        nan_differences += sum(x != y for x, y in zip(struct.iter_unpack(word, a.stdout),
                                                      struct.iter_unpack(word, b.stdout)))

    # The binary32 maxir * sample_rate product overflows signed int at this
    # rate. Upstream's native conversion can produce different results per CPU.
    rate = 100_000_000
    graph = (f"aevalsrc=exprs=0.5:s={rate}:n=8:d=0.0001[a];"
             f"afdelaysrc=d=1:t=9:r={rate}[ir];[a][ir]afir=maxir=60:minp=8:maxp=8[out]")
    a, b = (render(exe, graph, [], "f32le", "f32le", limit=1) for exe in (stock, candidate))
    if (a.returncode, a.stdout) != (b.returncode, b.stdout) or (not a.returncode and not a.stdout):
        raise ValueError(f"maxir sample limit conversion differs: {[a.returncode, b.returncode]}")
    refusal_count = refusals(stock, candidate, work)
    observed, parallel = [], []
    for executable in (stock, candidate):
        client, = linked_tests(executable.resolve().parent, work, [HERE / "tests/switch.c"])
        observed.append(subprocess.check_output([client]))
        if not parallel:
            parallel.append(subprocess.check_output([client, "five-serial"]))
        parallel.append(subprocess.check_output([client, "five-parallel"]))
    if not parallel[0] == parallel[1] == parallel[2]:
        raise ValueError("five-channel IR switching differs between stock serial, stock three-job, and checked three-job execution")
    if observed[0] != observed[1]:
        raise ValueError(f"IR switching, status or sample mismatch:\n{observed[0]!r}\n{observed[1]!r}")
    print(f"{outputs} finite PCM/FRAMECRC outputs ({regrouped} regrouped), {scalars} direct-convolution scalars, "
          f"{records} verified frame records, 92 NaNs ({nan_differences} encodings differ), "
          f"{refusal_count} refusals, high-rate exit {a.returncode}; "
          f"{len(observed[0].splitlines())} API events, five-channel switching with 1/3 jobs; max absolute error {maxima}")


def refusals(stock, candidate, work):
    a, b = work / "main.raw", work / "impulse.raw"
    a.write_bytes(pack(signal(37, 1), "f"))
    tests = (("minp=8:maxir=0.1", 817, True), ("minp=0", 5, True),
             ("precision=unavailable", 5, True), ("minp=1", 5, True),
             ("minp=8:precision=double", 5, False))
    for options, length, auto in tests:
        b.write_bytes(pack(impulse(length, 1), "f"))
        graph = f"[0:a][1:a]afir={options}[out]"
        one, two = (render(exe, graph, [(a, 1), (b, 1)], "f32le", "f32le", auto=auto)
                    for exe in (stock, candidate))
        if (not one.returncode or two.returncode != one.returncode or one.stdout != two.stdout):
            raise ValueError(f"expected equal refusal: {options}, taps={length}, "
                             f"exits={one.returncode}/{two.returncode}; {two.stderr.decode()}")
    return len(tests)


def checked_edges(stock, selected, work):
    # Startup uses the same clamp as a runtime bank selection. Stock indexes
    # beyond its pads on the out-of-range spelling, so use its valid spelling.
    primary = work / "main.raw"
    h0, h1 = work / "first.raw", work / "last.raw"
    main = signal(29, 1)
    primary.write_bytes(pack(main, "f"))
    h0.write_bytes(pack([[1]], "f"))
    h1.write_bytes(pack([[-0.25]], "f"))
    files = [(p, 1) for p in (primary, h0, h1)]
    base = "[0:a][1:a][2:a]afir=nbirs=2:irload=access:minp=8:maxp=8:irnorm=-1:ir="
    for mode in ("f32le", "framecrc"):
        a = render(stock, base + "1[out]", files, "f32le", mode)
        b = render(selected, base + "31[out]", files, "f32le", mode)
        data = compare(a, b, base, mode)
        if mode == "f32le":
            values = unpack(data, "f", 1)
            if len(values) != len(main) or any(abs(x[0] + y[0] * 0.25) > 1e-6 for x, y in zip(values, main)):
                raise ValueError("startup selected the wrong impulse response")

    # A 37-sample tail must never be read or written as a full 8192-sample
    # block. The first disabled block fades from the zero impulse to the input.
    h0.write_bytes(pack([[0]], "f"))
    for count, enable in ((37, "0"), (8192 + 37, "0"), (8192 + 37, "gte(t,1)")):
        main = signal(count, 1)
        primary.write_bytes(pack(main, "f"))
        graph = f"[0:a][1:a]afir=minp=8192:maxp=8192:irnorm=-1:enable='{enable}'[out]"
        run = render(selected, graph, [(primary, 1), (h0, 1)], "f32le", "f32le")
        run.check_returncode()
        values = unpack(run.stdout, "f", 1)
        if len(values) != count:
            raise ValueError(f"disabled final quantum produced {len(values)} samples, expected {count}")
        for i, ((actual,), (x,)) in enumerate(zip(values, main)):
            mix = (i % 8192 + 1) / 8192
            level = mix if i < 8192 else (1 if enable == "0" else 1 - mix)
            if not abs(actual - x * level) <= 2e-6:
                raise ValueError(f"disabled tail {count}/{enable}, sample {i}: {actual} vs {x * level}")

    out = subprocess.check_output([work / "switch", "terminal-ir"])
    print(out.decode(), end="")
    subprocess.run([work / "switch", "switch-tail"], check=True)
    print("Checked initial bank clamp, IR status and allocation recovery, and five partial bypass/switch quanta")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.stock, args.candidate, Path(directory))
        checked_edges(args.stock, args.candidate, Path(directory))
