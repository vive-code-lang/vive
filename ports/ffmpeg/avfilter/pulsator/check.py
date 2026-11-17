"""Compare the registered stereo pulsator across waveform, period and pulse width."""
import argparse
import math
from pathlib import Path
import struct
import subprocess


def render(exe, data, rate, channels, graph, mux, *, auto=True):
    args = [exe, "-nostdin", "-nostats", "-v", "error"]
    if not auto:
        args.append("-noauto_conversion_filters")
    return subprocess.run([*args, "-f", "f64le", "-ar", str(rate), "-ac", str(channels),
                           "-i", "pipe:0", "-af", graph, "-c:a", "pcm_f64le", "-f", mux, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, selected):
    count = records = refused = 0
    cases = (
        (53, 5, "timing=hz:hz=88.9:width=0:amount=.5:offset_r=1"),
        (101, 1, "timing=ms:ms=37:width=2:amount=1:offset_l=.7:offset_r=.3"),
        (2000, 19, "timing=bpm:bpm=277:width=1:amount=.719:level_in=3.2:level_out=.15"),
        (20, 29, "timing=hz:hz=5:width=1:amount=0:offset_l=1:offset_r=0"),
    )
    n = 451
    data = b"".join(struct.pack("<dd", math.sin(i * .17) * 1.3, math.cos(i * .21) - .14) for i in range(n))
    for mode in ("sine", "triangle", "square", "sawup", "sawdown"):
        for rate, packet, options in cases:
            graph = f"asetnsamples=n={packet}:p=0,apulsator=mode={mode}:{options}"
            for mux in ("f64le", "framecrc"):
                a, b = [render(exe, data, rate, 2, graph, mux) for exe in (stock, selected)]
                if a.returncode or b.returncode:
                    raise ValueError(f"{graph}: {a.stderr.decode()} {b.stderr.decode()}")
                if a.stdout != b.stdout:
                    first = next((i for i, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                                 min(len(a.stdout), len(b.stdout)))
                    raise ValueError(f"{graph}: {mux} mismatch at byte {first}")
                if mux == "f64le":
                    if len(a.stdout) != len(data):
                        raise ValueError(f"{graph}: lost samples")
                else:
                    frames = sum(line.startswith(b"0,") for line in a.stdout.splitlines())
                    if frames != (n + packet - 1) // packet:
                        raise ValueError(f"{graph}: lost frames")
                    records += frames
                count += 1
    for option, channels, auto in (("apulsator=mode=bad", 2, True), ("apulsator=width=2.01", 2, True),
                                   ("apulsator=enable=0", 2, True), ("apulsator", 1, False)):
        a, b = [render(exe, data, 2000, channels, option, "f64le", auto=auto) for exe in (stock, selected)]
        if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"{option}: expected matching refusal")
        refused += 1
    print(f"{count} exact PCM/FRAMECRC outputs, {records} frame records and {refused} option/format refusals")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    args.add_argument("--api", action="store_true", help="compare writable and retained inputs in four rounding modes")
    options = args.parse_args()
    check(options.stock, options.selected)
    if options.api:
        from avfilter.linked_tests import compare_linked_output
        compare_linked_output(options.stock, options.selected, Path(__file__).with_name("check_frame.c"), 4 * 2 * 127 * 16)
        print("8 writable/shared AVFilter frames matched across 4 hardware rounding modes")
