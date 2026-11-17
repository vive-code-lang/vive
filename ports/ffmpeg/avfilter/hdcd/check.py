"""Compare FFmpeg's registered HDCD decoder, packet diagnostics and FATE media."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryFile


FATE_TARGETS = (
    "fate-filter-hdcd-mix",
    "fate-filter-hdcd-mix-psoff",
    "fate-filter-hdcd-analyze-pe",
    "fate-filter-hdcd-analyze-lle",
    "fate-filter-hdcd-analyze-cdt",
    "fate-filter-hdcd-analyze-tgm",
    "fate-filter-hdcd-analyze-ltgm",
    "fate-filter-hdcd-analyze-pel",
    "fate-filter-hdcd-false-positive",
    "fate-filter-hdcd-detect-errors",
    "fate-filter-hdcd-20bit",
    "fate-filter-hdcd-mono",
    "fate-filter-hdcd-s16p",
    "fate-filter-hdcd-s32p",
)
MEDIA = (
    ("filter/hdcd.flac", ""),
    ("filter/hdcd-mix.flac", "process_stereo=false"),
    ("filter/hdcd-encoding-errors.flac", ""),
    ("filter/hdcd-false-positive.flac", ""),
    ("filter/hdcd-fake20bit.flac", "bits_per_sample=20"),
    ("audiomatch/tones_44100_mono.wav", ""),
    ("wavpack/lossless/16bit-partial.wv", ""),
    ("wavpack/lossless/24bit-partial.wv", "bits_per_sample=24"),
)
HDCD_LOG = re.compile(rb"^\[(?:Parsed_)?hdcd(?:_\d+)? @ [^\]]+\]\s*(.*)$")


def packet_bits(channel, rate):
    """Invert the detector's two delayed XORs to write the actual audio LSBs."""
    words = [(channel * 3, 0), (32, 0x7e0fa005), (8, 0x31 + channel),
             (32, 0x7e0fa006), (16, ((0x1a + channel) << 8) | (0xe5 - channel)),
             (32, 0x7e0fa005), (8, 0xc8), (32, 0x7e0fa006), (16, 0x1342),
             (rate // 8, 0), (32, 0x7e0fa006), (16, 0x30cf), (64, 0)]
    window = 0
    result = []
    for width, word in words:
        for i in range(width - 1, -1, -1):
            bit = ((word >> i) ^ (window >> 4) ^ (window >> 22)) & 1
            result.append(bit)
            window = ((window << 1) | bit) & 0xffffffffffffffff
    return result


def audio(depth, channels, rate):
    lanes = [packet_bits(ch, rate) for ch in range(channels)]
    data = bytearray()
    for i in range(max(map(len, lanes))):
        for ch, lane in enumerate(lanes):
            amplitude = (((i * 7919 + ch * 8189) & 65535) - 32768) << (depth - 16)
            value = (amplitude & ~1) | (lane[i] if i < len(lane) else 0)
            if depth == 16:
                data.extend(struct.pack("<h", value))
            else:
                data.extend(struct.pack("<i", value << (32 - depth)))
    return bytes(data)


def invoke(exe, args, graph, muxer, data):
    command = [exe, "-hide_banner", "-nostdin", "-nostats", "-v", "repeat+verbose",
               "-threads", "1", "-filter_threads", "1", *args, "-map", "0:a:0",
               "-af", graph, "-c:a", "pcm_s32le", "-f", muxer, "pipe:1"]
    with TemporaryFile() as source, TemporaryFile() as out, TemporaryFile() as err:
        if data is not None:
            source.write(data)
            source.seek(0)
        run = subprocess.run(command, stdin=source, stdout=out, stderr=err)
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(command, run.returncode, out.read(), err.read())


def diagnostics(stderr):
    return [m[1] for line in stderr.splitlines() if (m := HDCD_LOG.match(line))]


def first_difference(left, right):
    return next((i for i, (a, b) in enumerate(zip(left, right)) if a != b),
                min(len(left), len(right)))


def compare_case(name, stock, selected, args, graph, data=None):
    sizes = []
    for muxer in ("s32le", "framecrc"):
        a, b = (invoke(exe, args, graph, muxer, data) for exe in (stock, selected))
        for run in (a, b):
            if run.returncode:
                raise RuntimeError(f"{name} {muxer} exited {run.returncode}: "
                                   f"{run.stderr.decode(errors='replace')}")
        if a.stdout != b.stdout:
            raise ValueError(f"{name} {muxer} differs at byte {first_difference(a.stdout, b.stdout)}")
        expected, actual = diagnostics(a.stderr), diagnostics(b.stderr)
        if expected != actual:
            i = first_difference(expected, actual)
            raise ValueError(f"{name} HDCD report {i} differs: "
                             f"{expected[i:i + 1]!r} versus {actual[i:i + 1]!r}")
        if not any(line.startswith(b"Packets:") for line in expected):
            raise ValueError(f"{name} had no packet report")
        size = (len(a.stdout) if muxer == "s32le" else
                sum(line.startswith(b"0,") for line in a.stdout.splitlines()))
        if not size:
            raise ValueError(f"{name} emitted no {muxer} output")
        sizes.append(size)
    return sizes[0], sizes[1], expected


def raw_input(fmt, channels, rate):
    return ["-f", fmt, "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0"]


def synthetic(stock, selected):
    cases = (
        ("paired", 16, 2, 48000, "", "process_stereo=1"),
        ("mono", 16, 1, 44100, "", "process_stereo=1:bits_per_sample=20"),
        ("separate", 16, 2, 44100, "", "process_stereo=0:analyze_mode=lle"),
        ("pe", 16, 2, 48000, "aresample=osf=s16p,", "force_pe=1:analyze_mode=pe"),
        ("cdt", 20, 2, 48000, "", "bits_per_sample=20:analyze_mode=cdt"),
        ("mismatch", 24, 2, 44100, "aresample=osf=s32p,", "bits_per_sample=24:analyze_mode=tgm"),
    )
    pcm = frames = 0
    reports = []
    for name, depth, channels, rate, setup, opts in cases:
        args = raw_input("s16le" if depth == 16 else "s32le", channels, rate)
        graph = f"{setup}asetnsamples=n=113:p=0,hdcd=cdt_ms=100:{opts}"
        size, count, log = compare_case(name, stock, selected, args, graph, audio(depth, channels, rate))
        pcm += size
        frames += count
        reports.extend(log)
    text = b"\n".join(reports)
    for marker in (b"Packets: type: A+B", b"Control A almost", b"Control B check failed",
                   b"Unmatched target_gain", b"process_stereo disabled", b"falling back to 16"):
        if marker not in text:
            raise ValueError(f"Synthetic fixtures did not exercise {marker!r}")
    if not re.search(rb"cdt_expired: [1-9]", text):
        raise ValueError("Synthetic stream never expired its code-detect timer")

    surround = b"".join(struct.pack("<f", (i % 127 - 63) / 64) for i in range(6 * 960))
    size, count, _ = compare_case("autoconvert", stock, selected, raw_input("f32le", 6, 32000),
                                  "hdcd=disable_autoconvert=0", surround)
    return pcm + size, frames + count


def refusals(stock, selected):
    cases = (
        ("s16le", 2, 44100, "hdcd=analyze_mode=98", b"analyze_mode"),
        ("s16le", 2, 44100, "hdcd=cdt_ms=3", b"cdt_ms"),
        ("f32le", 2, 44100, "hdcd", b"Sample formats:"),
        ("s16le", 2, 8000, "hdcd", b"Sample rates:"),
        ("s16le", 6, 44100, "hdcd", b"Channel layouts:"),
    )
    for fmt, channels, rate, graph, marker in cases:
        args = raw_input(fmt, channels, rate)
        a, b = (invoke(exe, args, graph, "s32le", bytes(48)) for exe in (stock, selected))
        if not a.returncode or b.returncode != a.returncode or a.stdout or b.stdout:
            raise ValueError(f"{fmt}/{channels}/{rate} {graph}: refusal {a.returncode}/{b.returncode}")
        if marker not in a.stderr or marker not in b.stderr:
            raise ValueError(f"{fmt}/{channels}/{rate} {graph}: missing {marker!r}")
    return len(cases)


def fate(stock, selected, samples):
    size = frames = 0
    for filename, options in MEDIA:
        src = samples / filename
        graph = "hdcd" + ("=" + options if options else "")
        n, rows, _ = compare_case(filename, stock, selected, ["-i", src], graph)
        size += n
        frames += rows
    for exe in (stock, selected):
        build = exe.resolve().parent
        subprocess.run(["make", "-s", "-C", build, f"SAMPLES={samples.resolve()}", *FATE_TARGETS], check=True)
    return size, frames


def check(stock, selected, samples=None):
    total, frames = synthetic(stock, selected)
    rejected = refusals(stock, selected)
    print(f"HDCD: {total} synthetic PCM bytes, {frames} FRAMECRC records, packet reports "
          f"and {rejected} refusals matched", flush=True)
    if samples:
        total, frames = fate(stock, selected, samples)
        print(f"HDCD FATE: {len(MEDIA)} source files, {total} PCM bytes, {frames} FRAMECRC "
              f"records and {len(FATE_TARGETS)} upstream targets per build", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--samples", type=Path, help="FFmpeg FATE sample root")
    parser.add_argument("--native", action="store_true", help="run the retained-frame API check")
    args = parser.parse_args()
    check(args.stock, args.selected, args.samples)
    if args.native:
        from avfilter.hdcd.held import check as held
        held(args.stock, args.selected)
