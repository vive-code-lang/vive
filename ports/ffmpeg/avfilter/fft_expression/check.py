"""Compare registered FFT windows, AVExpr programs, cross-channel lookup and final frames."""
import argparse
from pathlib import Path
import math
import struct
from zlib import adler32
from avfilter.pcm_graph import render_pcm


def signal(channels, count):
    return b"".join(struct.pack("<f", .7 * math.sin((i + 2) * (ch + 1) * .19) +
                                .43 * math.cos((i + ch) * .087)) for i in range(count) for ch in range(channels))


def render(exe, pcm, channels, opts, mux, threads=1, auto=True):
    return render_pcm(exe, pcm, "f32le", 48000, channels, opts, mux, threads=threads, auto=auto)


def quiet_sign_choices(reference, actual):
    if len(reference) != len(actual):
        raise ValueError("flat-top FFT changed the output length")
    differences = 0
    for left, right in zip(struct.iter_unpack("<I", reference), struct.iter_unpack("<I", actual)):
        a, b = left[0], right[0]
        if a == b:
            continue
        if a ^ b != 0x80000000 or (a & 0x7fffffff) != 0x7fc00000:
            raise ValueError(f"flat-top FFT sample differs beyond a quiet-NaN sign: {a:08x}, {b:08x}")
        differences += 1
    return differences


def packet_times(pcm, framecrc, channels):
    offset = 0
    timing = []
    for line in framecrc.splitlines():
        if line.startswith(b"#"):
            timing.append(line)
            continue
        stream, dts, pts, duration, size, checksum = (int(s, 0) for s in line.split(b","))
        end = offset + size
        if size != 4 * duration * channels or adler32(pcm[offset:end], 0) != checksum:
            raise ValueError(f"flat-top frame at {pts}: wrong checksum or size")
        timing.append((stream, dts, pts, duration, size))
        offset = end
    if offset != len(pcm):
        raise ValueError("flat-top frame records do not cover the PCM stream")
    return timing


def check(stock, selected):
    cases = [
        (1, 17, 1, "afftfilt=win_size=16:overlap=0:win_func=rect"),
        (2, 23, 3, "afftfilt=win_size=32:overlap=.5:real='re*.67|re+im*.21':imag='im-.2*re'"),
        (6, 15, 4, "afftfilt=win_size=64:overlap=1:win_func=blackman:real='re||re*.731':imag='im'"),
        (2, 91, 2, "afftfilt=win_size=128:win_func=flattop:overlap=.875:real='re*(b+1)/(nb+1)+ch/chs':imag='im'"),
        (1, 81, 1, "afftfilt=win_size=48:win_func=hamming:overlap=.333:real='re/(1+pts/sr)':imag='im'"),
        (2, 1, 2, "afftfilt=win_size=16:overlap=.75:win_func=hann:real='re*.25':imag='im*.25':"
                   "enable='not(between(n,3,11))'"),
        (2, 31, 2, "afftfilt=win_size=64:win_func=kaiser:overlap=.5:real='':imag=''"),
    ]
    streams = frames = refused = nan_signs = 0
    for channels, packet, threads, options in cases:
        data = signal(channels, 267)
        chain = f"asetnsamples=n={packet}:p=0,{options}"
        pcm = None
        for mux in ("f32le", "framecrc"):
            a, b = [render(exe, data, channels, chain, mux, threads) for exe in (stock, selected)]
            if a.returncode or b.returncode:
                raise ValueError(f"{options}: {a.stderr.decode()} {b.stderr.decode()}")
            different = a.stdout != b.stdout
            if mux == "f32le":
                pcm = (a.stdout, b.stdout)
            if different and "win_func=flattop:" in options:
                if mux == "f32le":
                    nan_signs += quiet_sign_choices(*pcm)
                    different = False
                else:
                    different = packet_times(pcm[0], a.stdout, channels) != packet_times(pcm[1], b.stdout, channels)
            if different:
                off = next((j for j, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                           min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{options}: {mux} mismatch at {off}")
            if mux == "f32le" and len(a.stdout) != len(data):
                raise ValueError(f"{options}: short tail lost")
            if mux == "framecrc":
                frames += sum(line.startswith(b"0,") for line in b.stdout.splitlines())
            if a.stdout == b.stdout:
                streams += 1

    for size in (32, 64, 15 * 4):
        # Swapping source channels before a stock identity transform is an
        # independent oracle for cross-channel real/imag expressions. Stock
        # afftfilt can overwrite one channel's forward spectrum during the
        # expression pass, even with a single slice.
        opts = f"afftfilt=win_size={size}:overlap=.5:win_func=hann"
        source = signal(2, 341)
        swapped = b"".join(source[i + 4:i + 8] + source[i:i + 4] for i in range(0, len(source), 8))
        expect = render(stock, swapped, 2, opts, "f32le")
        chain = opts + ":real='real(b,1-ch)':imag='imag(b,1-ch)'"
        for threads in (1, 4):
            got = render(selected, source, 2, chain, "f32le", threads)
            if expect.returncode or got.returncode or expect.stdout != got.stdout:
                raise ValueError(f"{chain}, {threads} threads: cross-channel spectrum changed")

    for size in (17, 21, 25, 31):
        data = signal(2, size * 3 + 2)
        run = render(selected, data, 2, f"afftfilt=win_size={size}:overlap=0:win_func=rect", "f32le")
        if run.returncode or len(run.stdout) != len(data):
            raise ValueError(f"odd FFT size {size}: lost output")
        delta = max(abs(x[0] - y[0]) for x, y in zip(struct.iter_unpack("<f", data), struct.iter_unpack("<f", run.stdout)))
        if delta > 2e-6:
            raise ValueError(f"odd FFT size {size}: identity transform error {delta}")

    for opt, auto in (("afftfilt=real='('", True), ("afftfilt=win_size=12", True),
                      ("afftfilt=win_size=16:overlap=.999", True), ("aformat=sample_fmts=flt,afftfilt", False)):
        a, b = [render(exe, signal(2, 51), 2, opt, "f32le", auto=auto) for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{opt}: expected matching refusal")
        refused += 1
    print(f"{streams} exact PCM/FRAMECRC outputs, {frames} records, 6 channel-swap and 4 odd-FFT identity oracles, {refused} refusals, {nan_signs} quiet-NaN sign choices")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="verify retained inputs, PTS and caller-selected rounding")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.api:
        from avfilter.linked_tests import compare_linked_output
        compare_linked_output(args.stock, args.selected, Path(__file__).with_name("check_frame.c"), 4 * 3 * 129 * 4)
        print("12 retained input graphs matched under all rounding modes, including metadata, timestamps and short EOF")
