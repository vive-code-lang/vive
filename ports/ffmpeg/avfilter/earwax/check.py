"""Compare FFmpeg's registered headphone FIR across short and long frames."""
import argparse
from pathlib import Path
import random
from struct import pack
import subprocess


def samples():
    rng = random.Random(4481)
    # Impulses in opposite channels, opposite rails, then decorrelated noise.
    frames = [(32767, 0), *[(0, 0)] * 33, (0, -32768), *[(0, 0)] * 37]
    frames += [(32767, -32768), (-32768, 32767)] * 35
    frames += [(rng.randrange(-32768, 32768), rng.randrange(-32768, 32768)) for _ in range(229)]
    return b"".join(pack("<hh", *pair) for pair in frames)


def render(exe, data, graph, mux, *, rate=44100, channels=2):
    return subprocess.run([exe, "-nostdin", "-v", "error", "-filter_threads", "1",
                           "-noauto_conversion_filters", "-f", "s16le", "-ar", str(rate),
                           "-ac", str(channels), "-i", "pipe:0", "-af", graph,
                           "-c:a", "pcm_s16le", "-f", mux, "pipe:1"],
                          input=data, capture_output=True)


def check(stock, selected):
    data = samples()
    sample_count = len(data) // 4
    reference = None
    pairs = frames = 0
    for size in (1, 7, 31, 32, 33, 129, 4096):
        graph = f"aresample=osf=s16p,asetnsamples=n={size}:p=0,earwax,aresample=osf=s16"
        for mux in ("s16le", "framecrc"):
            expect, got = (render(exe, data, graph, mux) for exe in (stock, selected))
            for result in (expect, got):
                if result.returncode:
                    raise ValueError(result.stderr.decode())
            if expect.stdout != got.stdout:
                raise ValueError(f"{mux}: size {size} differs")
            if mux == "s16le":
                if reference is None:
                    reference = expect.stdout
                if len(got.stdout) != len(data) or got.stdout != reference or got.stdout == data:
                    raise ValueError(f"sample history mismatch for size {size}")
            else:
                count = sum(row.startswith(b"0,") for row in got.stdout.splitlines())
                if count != (sample_count + size - 1) // size:
                    raise ValueError(f"unexpected frame boundaries for size {size}: {count}")
                frames += count
            pairs += 1
    rejected = 0
    for rate, count, layout, fmt in [(48000, 2, "stereo", "s16p"),
                                      (44100, 1, "mono", "s16p"),
                                      (44100, 2, "stereo", "flt")]:
        graph = (f"aresample=osf={fmt},aformat=sample_fmts={fmt}:sample_rates={rate}:"
                 f"channel_layouts={layout},earwax,aresample=osf=s16")
        a, b = (render(exe, data, graph, "s16le", rate=rate, channels=count) for exe in (stock, selected))
        if a.returncode <= 0 or a.returncode != b.returncode or a.stdout or b.stdout:
            raise ValueError(f"unexpected status for unsupported shape {rate}/{layout}/{fmt}")
        rejected += 1
    print(f"{pairs} identical PCM/FRAMECRC outputs, {frames} matching frames, {rejected} negotiation refusals")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("selected", type=Path)
    args = cli.parse_args()
    check(args.stock, args.selected)
