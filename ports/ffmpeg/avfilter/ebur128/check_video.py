"""Compare the registered EBU meter's RGB frames, timestamps and size admission."""
import argparse
from pathlib import Path
import math
import struct
import subprocess
import tempfile


def signal(rate, channels, seconds):
    levels = (0, .006, .42, .98, .12, .51, .004, .8)
    out = bytearray()
    for i in range(round(rate * seconds)):
        for ch in range(channels):
            level = levels[(i * 3 // rate + ch) % len(levels)]
            out.extend(struct.pack("<d", level * math.sin(i * (216 + 27 * ch) * math.tau / rate)))
    return out


def video(exe, audio, dest, rate, channels, step, options, mux):
    graph = (f"[0:a]asetnsamples=n={step}:p=0,asetpts=PTS+1234,"
             f"ebur128=video=1:{options}[meter][audio];[audio]anullsink")
    return subprocess.run([exe, "-v", "error", "-nostdin", "-nostats", "-filter_complex_threads", "1",
                           "-copyts", "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-filter_complex", graph, "-map", "[meter]", "-c:v", "rawvideo", "-threads:v", "1",
                           "-pix_fmt", "rgb24", "-fps_mode", "passthrough", "-enc_time_base:v", "filter",
                           "-f", mux, "pipe:1"], input=audio, stdout=dest, stderr=subprocess.PIPE)


def compare(stock, selected):
    streams = frames = 0
    cases = (
        (8000, 1, .37, 313, 640, 480, "meter=9:dualmono=1"),
        (48000, 2, 3.37, 577, 657, 493, "meter=13:gauge=s:scale=LU:target=-11"),
        (11025, 2, 3.61, 171, 704, 512, "meter=18:gauge=m:scale=LUFS:target=0"),
    )
    for rate, channels, seconds, step, w, h, opts in cases:
        settings = f"size={w}x{h}:{opts}"
        audio = signal(rate, channels, seconds)
        for mux in ("rawvideo", "framecrc"):
            with tempfile.TemporaryFile() as first, tempfile.TemporaryFile() as second:
                for exe, dest in ((stock, first), (selected, second)):
                    res = video(exe, audio, dest, rate, channels, step, settings, mux)
                    if res.returncode:
                        raise ValueError(f"{exe} {settings} {mux} exited {res.returncode}: {res.stderr[-800:]!r}")
                    dest.seek(0)
                count = 0
                if mux == "rawvideo":
                    while True:
                        a, b = first.read(3*w*h), second.read(3*w*h)
                        if a != b:
                            at = next((j for j,(x,y) in enumerate(zip(a,b)) if x!=y), min(len(a),len(b)))
                            raise ValueError(f"{settings} frame {count}, RGB at ({at//3%w}, {at//3//w}): "
                                             f"{a[at:at+3]!r} / {b[at:at+3]!r}")
                        if not a: break
                        count += 1
                    if not count:
                        raise ValueError(f"{settings} produced no frames")
                    frames += count
                elif first.read() != second.read():
                    raise ValueError(f"{settings} framecrc timestamps or samples differ")
                streams += 1
    audio = signal(8000, 1, .11)
    for size in ("639x480", "640x479"):
        results = [video(exe, audio, subprocess.PIPE, 8000, 1, 111, "size="+size, "rawvideo")
                   for exe in (stock, selected)]
        if (not results[0].returncode or results[0].returncode != results[1].returncode
                or any(run.stdout or b"minimum size is 640x480" not in run.stderr for run in results)):
            raise ValueError(f"minimum meter size refusal differs for {size}")
    audio = signal(8000, 1, .13)
    for exe in (stock, selected):
        result = subprocess.run([exe, "-v", "error", "-f", "f64le", "-ar", "8000", "-ac", "1",
                                 "-i", "pipe:0", "-af", "ebur128=video=0:size=30x20", "-c:a", "pcm_f64le",
                                 "-f", "f64le", "pipe:1"], input=audio, capture_output=True)
        if result.returncode or result.stdout != audio:
            raise ValueError(f"{exe}: an audio-only meter must forward its input independently of video dimensions")
    print(f"ebur128 video: {frames} exact RGB frames, {streams} PCM-driven RGB/framecrc outputs and two size refusals")


def compare_held(stock, selected):
    from upstream.api_client import build_test_client

    observed = []
    with tempfile.TemporaryDirectory() as temporary:
        for exe in (stock, selected):
            probe = build_test_client(exe.resolve().parent, Path(__file__).with_name("held_video.c"),
                                      Path(temporary)/"held-meter")
            observed.append(subprocess.check_output([probe]).splitlines())
    a,b = observed
    if not a or a != b:
        i = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y),min(len(a),len(b)))
        raise ValueError(f"retained video graph differs at picture {i}: {a[i:i+1]} / {b[i:i+1]}")
    print(f"ebur128 video: {len(a)} matching retained picture/PTS observations across four rounding modes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--native",action="store_true")
    args = parser.parse_args()
    compare(args.stock, args.selected)
    if args.native:
        compare_held(args.stock, args.selected)
