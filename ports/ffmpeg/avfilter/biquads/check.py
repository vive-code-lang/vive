"""Compare all registered biquad filters and topologies on the host's native FP target."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile


FILTERS = {
    "lowpass": "frequency=2045", "highpass": "frequency=2740",
    "bandpass": "frequency=1241", "bandreject": "frequency=1241",
    "allpass": "frequency=721", "equalizer": "frequency=1733:gain=8.37",
    "bass": "frequency=736:gain=2.813", "lowshelf": "frequency=719:gain=-2.63",
    "highshelf": "frequency=5242:gain=4.173", "treble": "frequency=6232:gain=-3.67",
    "tiltshelf": "frequency=1423:gain=-2.73",
    "biquad": "a0=1:a1=-0.73:a2=0.12:b0=0.37:b1=0.14:b2=0.08",
}
FORMATS = {"s16": "h", "s32": "i", "f32": "f", "f64": "d"}
FORMS = ("di", "dii", "tdi", "tdii", "latt", "svf", "zdf")


def pcm(precision):
    kind = FORMATS[precision]
    data = bytearray()
    for sample in range(191):
        for ch in range(2):
            x = 1.1 * math.sin((sample + ch * 7.3) * .729) + math.cos((sample - ch) * .137) / 5
            if kind in "hi":
                top = 1 << (8 * struct.calcsize(kind) - 1)
                x = min(top - 1, max(-top, round(x * top)))
            data.extend(struct.pack("<" + kind, x))
    return bytes(data)


def filter_graphs(name, precision):
    for form in FORMS:
        yield form, (f"asetnsamples=n=17:p=0,{name}={FILTERS[name]}:transform={form}"
                     f":precision={precision}:mix=0.637")
    # A short tail must drain the backward pass. A bypassed middle frame
    # must keep the history that the original filter carries when disabled.
    base = f"asetnsamples=n=17:p=0,{name}={FILTERS[name]}:precision={precision}"
    if name == "lowpass":
        yield "block", base + ":blocksize=23"
        yield "left", base + ":channels=FL:normalize=1"
        yield "bypass", f"lowpass=frequency=26000:precision={precision}"
        yield "retune", (f"asetnsamples=n=17:p=0,asendcmd=c='0.001 lowpass@v f 6203',"
                         f"lowpass@v=frequency=410:precision={precision}")
    yield "timeline", base + ":enable='not(between(n,2,4))'"


def render(exe, dest, precision, source, graphs, channels=2, *, check=True):
    args = [exe, "-hide_banner", "-v", "error", "-nostdin", "-y", "-filter_threads", "1",
            "-f", precision + "le", "-ar", "48000", "-ac", str(channels), "-i", "pipe:0"]
    for label, graph in graphs:
        args.extend(["-map", "0:a", "-af", graph, "-c:a", "pcm_" + precision + "le",
                     "-threads:a", "1", "-f", precision + "le", dest / label])
    return subprocess.run(args, input=source, stdout=subprocess.DEVNULL,
                          stderr=None if check else subprocess.PIPE, check=check)


def special_samples(precision):
    width = struct.calcsize(FORMATS[precision])
    sign = 1 << (8 * width - 1)
    fraction = 23 if width == 4 else 52
    inf = sign - (1 << fraction)
    nan = inf | (1 << (fraction - 1))
    finite = [struct.pack("<" + FORMATS[precision], math.sin(i * .21)) for i in range(83)]
    for injected in ([nan | 53], [sign | inf | 33], [inf], [nan | 53, nan | 18, sign | inf | 33, inf]):
        data = finite.copy()
        data[15:15 + len(injected)] = [bits.to_bytes(width, "little") for bits in injected]
        yield b"".join(data), inf, sign - 1
    yield b"".join((sign if i & 1 else 0).to_bytes(width, "little") for i in range(83)), inf, sign - 1


def check_special(stock, candidate, a, b, precision):
    width = struct.calcsize(FORMATS[precision])
    graphs = tuple((form, f"asetnsamples=n=17:p=0,biquad={FILTERS['biquad']}:mix=.637"
                          f":precision={precision}:transform={form}") for form in FORMS)
    count = payloads = 0
    for data, infinity, magnitude in special_samples(precision):
        render(stock, a, precision, data, graphs, 1)
        render(candidate, b, precision, data, graphs, 1)
        for form, _ in graphs:
            want, got = ((path / form).read_bytes() for path in (a, b))
            if len(want) != len(data) or len(got) != len(data):
                raise ValueError(f"special {precision}/{form}: truncated PCM")
            different_nan = False
            for offset in range(0, len(data), width):
                x, y = (int.from_bytes(buf[offset:offset + width], "little") for buf in (want, got))
                if x == y:
                    continue
                if min(x & magnitude, y & magnitude) <= infinity:
                    raise ValueError(f"special {precision}/{form} at {offset}: {x:#x} vs {y:#x}")
                different_nan = True
            payloads += different_nan
            count += 1
    return count, payloads


def check(stock, candidate, names, formats):
    mismatches = []
    compared = special = payloads = 0
    with tempfile.TemporaryDirectory() as tmp:
        a, b = (Path(tmp) / name for name in ("stock", "vive"))
        a.mkdir()
        b.mkdir()
        for precision in formats:
            source = pcm(precision)
            for name in names:
                graphs = tuple(filter_graphs(name, precision))
                render(stock, a, precision, source, graphs)
                render(candidate, b, precision, source, graphs)
                for label, graph in graphs:
                    reference, actual = ((path / label).read_bytes() for path in (a, b))
                    if len(reference) != len(source):
                        raise ValueError(f"{graph} returned {len(reference)} bytes for {len(source)} input bytes")
                    if label == "bypass" and reference != source:
                        raise ValueError(f"{graph} changed a bypassed sample")
                    if reference != actual:
                        first = next((i for i, pair in enumerate(zip(reference, actual))
                                      if pair[0] != pair[1]), min(len(reference), len(actual)))
                        mismatches.append((name, precision, label, first, len(actual)))
                    compared += 1
            if "biquad" in names and precision.startswith("f"):
                n, p = check_special(stock, candidate, a, b, precision)
                special += n
                payloads += p
        if "lowpass" in names:
            for option in ("precision=unknown", "poles=4"):
                failed = []
                for exe, directory in ((stock, a), (candidate, b)):
                    run = render(exe, directory, "f32", pcm("f32"),
                                 (("refused", "lowpass=" + option),), check=False)
                    output = directory / "refused"
                    if not run.returncode or (output.exists() and output.stat().st_size):
                        raise ValueError(f"{exe}: expected rejection for {option}")
                    failed.append(run.returncode)
                if failed[0] != failed[1]:
                    raise ValueError(f"{option}: different rejection statuses {failed}")
            print("2 matching invalid option refusals")
    print(f"{compared - len(mismatches)}/{compared} registered PCM outputs matched")
    if special:
        print(f"{special} exceptional-input outputs matched every non-NaN bit and NaN classification"
              f" ({payloads} with differing arithmetic NaN bits)")
    for name, precision, label, first, size in mismatches:
        print(f"{name} {precision} {label}: mismatch at byte {first} (output {size} bytes)")
    return not mismatches


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--filter", choices=FILTERS, nargs="+", default=FILTERS)
    parser.add_argument("--precision", choices=FORMATS, nargs="+", default=FORMATS)
    args = parser.parse_args()
    raise SystemExit(0 if check(args.stock, args.candidate, args.filter, args.precision) else 1)
