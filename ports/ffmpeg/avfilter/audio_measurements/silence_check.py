"""Compare silence metadata, chronological log messages and forwarded PCM with FFmpeg."""
import argparse
from itertools import zip_longest
from pathlib import Path
import re
import struct
import subprocess
import tempfile


FORMATS = {
    "s16": ("h", "s16", 32767), "s32": ("i", "s32", 2147483647),
    "f32": ("f", "flt", None), "f64": ("d", "dbl", None),
}
EVENT = re.compile(rb"(?:channel: \d+ \| )?silence_(?:start|end): [^\r\n]+")


def audio(fmt, channels):
    code, _, maximum = FORMATS[fmt]
    payload = bytearray()
    for i in range(161):
        for ch in range(channels):
            # Different channels enter and leave silence in the same frame.
            t = (i + 3 * ch) % 41
            if t < 15 or i >= 150:
                value = 0
            elif t < 22:
                value = (-1 if (i + ch) % 2 else 1) * (int(maximum * .25) if maximum else .25)
            elif t < 27:
                value = int(maximum * .25) - 1 if maximum else .249
            elif t == 27:
                value = maximum if maximum else float("nan")
            elif t == 28:
                value = -maximum - 1 if maximum else float("inf")
            else:
                value = -(maximum // 2) if maximum else -.5
            payload.extend(struct.pack("<" + code, value))
    return bytes(payload)


def run(exe, fmt, layout, planar, mono, frame, noise, duration, pts, source, metadata):
    raw = fmt + "le"
    sample_format = FORMATS[fmt][1] + ("p" if planar else "")
    graph = (f"aformat=sample_fmts={sample_format},asetnsamples=n={frame}:p=0,asetpts={pts},"
             f"silencedetect=n={noise}:d={duration}:m={mono},ametadata=mode=print:file={metadata}")
    args = [exe, "-hide_banner", "-nostdin", "-nostats", "-v", "info", "-filter_threads", "1",
            "-f", raw, "-ar", "1000", "-ch_layout", layout, "-i", "pipe:0",
            "-af", graph, "-c:a", "pcm_" + raw, "-f", raw, "pipe:1"]
    proc = subprocess.run(args, input=source, capture_output=True)
    if proc.returncode:
        raise RuntimeError(f"{exe} {graph}: {proc.stderr.decode()}")
    if proc.stdout != source:
        raise ValueError(f"{exe} {graph}: the detector changed the input PCM")
    return metadata.read_bytes(), EVENT.findall(proc.stderr)


def check(stock, selected):
    cases = [(fmt, "stereo", 2, planar, mono, 71 if planar else 6, ".25", "0.003", "PTS-27")
             for fmt in FORMATS for planar in (False, True) for mono in (0, 1)]
    cases += [
        ("f32", "hexadecagonal", 16, True, 1, 19, ".25", "0.004", "PTS"),
        ("f64", "stereo", 2, False, 0, 7, ".25", "0", "NAN"),
        ("s16", "stereo", 2, True, 0, 13, "0", "0.003", "PTS"),
        ("s16", "stereo", 2, False, 1, 7, "2", "0.002", "PTS"),
        ("s16", "stereo", 2, True, 1, 7, "2.3", "0.002", "PTS"),
        ("s32", "stereo", 2, True, 0, 7, "1e20", "0.002", "PTS"),
    ]
    messages = metadata_frames = 0
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for idx, (fmt, layout, channels, planar, mono, frame, noise, duration, pts) in enumerate(cases):
            source = audio(fmt, channels)
            samples = [run(exe, fmt, layout, planar, mono, frame, noise, duration, pts, source, root / f"{idx}-{j}")
                       for j, exe in enumerate((stock, selected))]
            if samples[0] != samples[1]:
                for label, before, after in (("metadata", samples[0][0].splitlines(), samples[1][0].splitlines()),
                                             ("log", samples[0][1], samples[1][1])):
                    for line, (want, got) in enumerate(zip_longest(before, after), 1):
                        if want != got:
                            raise ValueError(f"{cases[idx]}: {label} line {line}: stock {want!r}, selected {got!r}")
            metadata, events = samples[0]
            if noise == ".25" and pts != "NAN":
                if b"lavfi.silence_start" not in metadata or b"lavfi.silence_end" not in metadata or not events:
                    raise ValueError(f"{cases[idx]}: expected both silence transitions")
            messages += len(events)
            metadata_frames += metadata.count(b"frame:")
    print(f"silencedetect: {len(cases)} identical PCM outputs, {messages} ordered log events, "
          f"{metadata_frames} frames carrying identical metadata")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    args = parser.parse_args()
    check(args.stock, args.selected)
