"""Compare registered binaural rendering using generated PCM and independent HRIR streams."""
import argparse
from pathlib import Path
from random import Random
import re
from struct import iter_unpack, pack
import subprocess
from tempfile import TemporaryDirectory


LAYOUTS = {1: "mono", 2: "stereo", 3: "3.0", 4: "quad", 5: "5.0",
           6: "5.1", 12: "7.1.4"}
CHANNELS = {1: "FC", 2: "FL|FR", 6: "FL|FR|FC|LFE|BL|BR"}


def file(folder, name, count, channels, *, impulse=False):
    path = folder / name
    rng = Random(7 + channels + sum(name.encode()))
    pcm = bytearray()
    for n in range(count):
        for c in range(channels):
            if impulse:
                value = ((c + 1) * .125 if n == c % 5 else
                         (rng.randrange(-8, 9) / 256 if n % 7 == 0 else 0.0))
            else:
                value = rng.randrange(-512, 513) / 256 if n % 5 else (c + 1) / 4
            pcm.extend(pack("<f", value))
    path.write_bytes(pcm)
    return path, channels


def render(exe, inputs, options, output="f32le", cpu=None, *, verbose=False):
    args = [exe, "-v", "warning" if verbose else "error", "-nostdin", "-noauto_conversion_filters",
            "-filter_complex_threads", "2"]
    if cpu is not None:
        args += ["-cpuflags", cpu]
    for path, channels in inputs:
        args += ["-f", "f32le", "-ar", "48000", "-ch_layout", LAYOUTS.get(channels, f"{channels}C"), "-i", path]
    tags = "".join(f"[{i}:a]" for i in range(len(inputs)))
    return subprocess.run([*args, "-filter_complex", tags + "headphone=" + options + "[stereo]",
                           "-map", "[stereo]", "-c:a", "pcm_f32le", "-f", output, "pipe:1"],
                          capture_output=True)


def changed_nan_payloads(expected, actual):
    if len(expected) != len(actual):
        return 0
    changed = 0
    for (a,), (b,) in zip(iter_unpack("<I", expected), iter_unpack("<I", actual)):
        if a != b:
            if (a & 0x7fc00000) != 0x7fc00000 or (b & 0x7fc00000) != 0x7fc00000:
                return 0
            changed += 1
    return changed


def crc_metadata(data):
    return [line.rsplit(b",", 1)[0] if line.startswith(b"0,") else line for line in data.splitlines()]


def check(stock, selected, scalar_stock=None):
    pairs = records = refusals = scalar_pairs = changed_words = 0
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        cases = [
            ("mono", 1, 2137, [7], "stereo", "FC", ""),
            ("exceptional", 2, 1028, [9, 5], "stereo", "FL|FR", ""),
            ("stereo", 2, 3103, [32, 13], "stereo", "FL|FR", ":gain=7"),
            ("wider second IR", 2, 1127, [8, 23], "stereo", "FL|FR", ""),
            ("mapped", 2, 119, [5, 49], "stereo", "FR|?removed?|FL|FR", ":gain=-2"),
            ("packed", 2, 2179, [37], "multich", "FL|FR", ""),
            ("surround", 6, 1299, [33], "multich", CHANNELS[6], ":lfe=5:gain=1"),
        ]
        for name, channels, count, lengths, form, mapping, opts in cases:
            source = file(folder, "main", count, channels)
            if name == "exceptional":
                raw = bytearray(source[0].read_bytes())
                edges = (1, 0x80000000, 0x7f800000, 0xff800000,
                         0x7fc00017, 0xffc00042, 0x7f800003, 0x7fc00091)
                raw[64:64 + 4 * len(edges)] = pack("<8I", *edges)
                source[0].write_bytes(raw)
            responses = [file(folder, f"ir{i}", n, (4 if name == "wider second IR" and i == 1 else 2) if form == "stereo" else channels * 2, impulse=True)
                         for i, n in enumerate(lengths)]
            if name == "exceptional":
                raw = bytearray(responses[0][0].read_bytes())
                raw[16:32] = pack("<4I", 0x7fc01000, 0xffc04000, 0xff800061, 0x7f80000b)
                responses[0][0].write_bytes(raw)
            for domain in ("time", "freq"):
                settings = f"map={mapping}:type={domain}:hrir={form}:size=1024{opts}"
                for cpu in (None, "0"):
                    changed = 0
                    for fmt in ("f32le", "framecrc"):
                        a, b = (render(exe, [source, *responses], settings, fmt, cpu)
                                for exe in (stock, selected))
                        for result in (a, b):
                            if result.returncode:
                                raise ValueError(f"{name}/{domain}/{cpu}: {result.stderr.decode()}")
                        if a.stdout != b.stdout:
                            if name == "exceptional" and domain == "freq" and scalar_stock:
                                other = render(scalar_stock, [source, *responses], settings, fmt, cpu)
                                if fmt == "f32le":
                                    changed = changed_nan_payloads(a.stdout, b.stdout)
                                    changed_words += changed
                                elif crc_metadata(a.stdout) != crc_metadata(b.stdout):
                                    changed = 0
                                if not changed or other.returncode or other.stdout != b.stdout:
                                    raise ValueError(f"{name}/{domain}/{cpu}/{fmt}: scalar stock or metadata mismatch")
                                scalar_pairs += 1
                            else:
                                if name == "exceptional" and domain == "freq" and fmt == "f32le":
                                    count = changed_nan_payloads(a.stdout, b.stdout)
                                    if count:
                                        raise ValueError(f"{name}/{cpu}: {count} quiet-NaN sample words differ from "
                                                         "default stock. Supply --scalar-stock to compare the scalar loop.")
                                at = next((j for j, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                                          min(len(a.stdout), len(b.stdout)))
                                raise ValueError(f"{name}/{domain}/{cpu}/{fmt}: byte {at}, sizes {len(a.stdout)}, {len(b.stdout)}")
                        if fmt == "f32le":
                            if len(b.stdout) != count * 8 or not any(b.stdout):
                                raise ValueError(f"{name}: missing stereo samples")
                        else:
                            n = sum(row.startswith(b"0,") for row in b.stdout.splitlines())
                            if n != (count + 1023) // 1024:
                                raise ValueError(f"{name}: incorrect frame boundaries ({n})")
                            records += n
                        pairs += 1
        # An impulse at the input exposes each HRIR channel's amplitude and lag.
        p, nc = file(folder, "impulse", 0, 1)
        p.write_bytes(pack("<4f", .5, 0, 0, 0))
        q, nr = file(folder, "response", 0, 2)
        q.write_bytes(pack("<4f", 1, 0, 0, -.5))
        control = pack("<8f", .5, 0, 0, -.25, 0, 0, 0, 0)
        for exe in (stock, selected):
            result = render(exe, [(p,nc),(q,nr)], "map=FC:gain=3:type=time")
            if result.returncode or result.stdout != control:
                raise ValueError(f"{exe}: asymmetric unit-gain impulse failed")
        # Check the inclusive IR limit in the time domain without paying
        # for a maximum-size FFT. A single signal sample exercises all taps.
        maximum = [file(folder, "main", 1, 1), file(folder, "ir", 65536, 2, impulse=True)]
        a, b = (render(exe, maximum, "map=FC:type=time:gain=3") for exe in (stock, selected))
        if a.returncode or b.returncode or a.stdout != b.stdout or len(b.stdout) != 8:
            raise ValueError("65536-sample HRIR did not render the same pair")
        pairs += 1
        noisy = [file(folder, "main", 1647, 1), file(folder, "ir", 9, 2, impulse=True)]
        for domain in ("time", "freq"):
            a, b = (render(exe, noisy, f"map=FC:gain=35:type={domain}", verbose=True)
                    for exe in (stock, selected))
            warning = rb"([0-9]+) of ([0-9]+) samples clipped"
            if a.returncode or b.returncode or not re.findall(warning, a.stderr):
                raise ValueError("expected clipping in the high-gain signal")
            if a.stdout != b.stdout or re.findall(warning, a.stderr) != re.findall(warning, b.stderr):
                raise ValueError(f"clipping count differs in {domain} mode")
            pairs += 1
        # There are 65 packed response pairs and only one mapped channel.
        # Stock indexes its 64-entry map out of bounds here. The stereo
        # pair for the mapped channel is an independent, defined oracle.
        signal = file(folder, "main", 1041, 1)
        wide = file(folder, "wide", 3, 130, impulse=True)
        packed = wide[0].read_bytes()
        first = folder / "mapped-pair"
        first.write_bytes(b"".join(packed[i * 520:i * 520 + 8] for i in range(3)))
        for domain in ("time", "freq"):
            opts = f"map=FC:type={domain}:hrir=multich"
            a = render(stock, [signal, (first, 2)], opts)
            b = render(selected, [signal, wide], opts)
            if a.returncode or b.returncode or a.stdout != b.stdout:
                raise ValueError(f"extra unmapped {domain} response pair changed the output")
            pairs += 1
        for description, inputs, opts in [
            ("IR count", [file(folder, "main", 21, 2), file(folder, "ir", 3, 2)], "map=FL"),
            ("packed channels", [file(folder, "main", 22, 2), file(folder, "ir", 4, 2)], "map=FL|FR:hrir=multich"),
            ("long IR", [file(folder, "main", 24, 1), file(folder, "long", 65537, 2, impulse=True)], "map=FC"),
        ]:
            a, b = (render(exe, inputs, opts) for exe in (stock, selected))
            if a.returncode <= 0 or a.returncode != b.returncode or a.stdout or b.stdout:
                raise ValueError(f"{description}: unexpected refusal {a.returncode}, {b.returncode}")
            refusals += 1
        empty = [file(folder, "main", 23, 1), file(folder, "empty", 0, 2)]
        # Stock continuously requests frames from this exhausted pad.
        failure = render(selected, empty, "map=FC")
        if failure.returncode <= 0 or failure.stdout or b"No samples provided" not in failure.stderr:
            raise ValueError("expected an empty HRIR to produce its missing-samples error")
        refusals += 1
        narrow = [file(folder, "main", 29, 2), file(folder, "ir0", 3, 2), file(folder, "ir1", 5, 1)]
        # Stock reads two floats per sample, beyond the final mono input.
        failure = render(selected, narrow, "map=FL|FR")
        if failure.returncode <= 0 or failure.stdout or b"Stereo HRIR input" not in failure.stderr:
            raise ValueError("expected undersized stereo IR storage to be rejected")
        refusals += 1
    if scalar_pairs:
        print(f"{scalar_pairs} additional results match scalar stock exactly; "
              f"{changed_words} quiet-NaN sample words differ from vectorized stock")
    print(f"{pairs - scalar_pairs} identical default-stock PCM/FRAMECRC results, {records} frame records, asymmetric impulse, {refusals} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--scalar-stock", type=Path,
                        help="independent stock executable with only af_headphone.c compiled without loop vectorization")
    args = parser.parse_args()
    check(args.stock, args.selected, args.scalar_stock)
