"""Compare registered adeclick/adeclip restoration, timestamps and reports."""
import argparse
import math
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile


SUMMARY = re.compile(rb"Detected (?:clicks|clips) in (\d+) of (\d+) samples \(([^)]+)%\)\.")


def fixtures():
    # The changing background keeps the autoregression well-conditioned.
    def sample(i, ch, mode):
        base = .32 * math.sin(i * (.097 + .013 * ch)) + .12 * math.sin(i * .379)
        base += .02 * (((i * 7919 + ch * 1789) & 4095) / 2048 - 1)
        if mode == "silence":
            return 0.
        if mode == "impulses" and (i + 17 * ch) % 133 in (56, 58, 59):
            return .98 if i & 1 else -.95
        if mode == "clipped":
            return max(-.24, min(.24, base))
        if mode == "nonfinite" and i % 331 == 170:
            return float("nan") if ch == 0 else float("inf")
        return base

    cases = (
        ("isolated", "adeclick", "w=40:o=80:a=4:t=1.8:b=8", "impulses", 8000, 2, 2701, 1, True),
        # In the first window this threshold meets the residual at sample 57.
        ("threshold-tie", "adeclick", "w=40:o=75:a=4:t=1.2859871266337985:b=0", "impulses", 8000, 2, 401, 1, True),
        ("separate-channels", "adeclick", "w=10:o=50:a=1:t=2:m=save", "impulses", 6000, 6, 973, 4, True),
        ("silence", "adeclick", "m=save", "silence", 8000, 1, 107, 1, False),
        ("uncorrected", "adeclick", "threshold=100:m=add", "background", 8000, 2, 1544, 2, False),
        ("nonfinite", "adeclick", "m=save", "nonfinite", 8000, 2, 880, 1, None),
        ("disabled", "adeclick", "enable=0", "impulses", 8000, 2, 987, 2, False),
        ("clipped", "adeclip", "w=20:o=75:a=4:t=1.1:hsize=211:m=save", "clipped", 8000, 2, 1433, 2, True),
        ("overlap-add", "adeclip", "w=30:o=88:a=3:t=1.2:n=501:m=add", "clipped", 11025, 1, 1525, 1, True),
        ("timeline", "adeclip", "w=12:threshold=2:m=save:enable='gte(t,0.04)'",
         "clipped", 8000, 2, 889, 4, True),
        ("quiet-tail", "adeclip", "m=add", "silence", 8000, 1, 1, 1, False),
    )
    for name, filt, opts, mode, rate, channels, length, threads, correction in cases:
        data = b"".join(struct.pack("<d", sample(i, ch, mode))
                        for i in range(length) for ch in range(channels))
        yield name, rate, channels, f"asetnsamples=n=73:p=0,{filt}={opts}", data, threads, correction


def render(exe, file, rate, channels, graph, threads, mux):
    cmd = [exe, "-hide_banner", "-nostdin", "-nostats", "-v", "info", "-filter_threads", str(threads),
           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", file, "-af", graph,
           "-c:a", "pcm_f64le", "-f", mux, "pipe:1"]
    with TemporaryFile() as output, TemporaryFile() as error:
        result = subprocess.run(cmd, stdout=output, stderr=error)
        output.seek(0)
        error.seek(0)
        return result.returncode, output.read(), error.read()


def compare(stock, candidate, directory, row):
    name, rate, channels, graph, data, threads, correction = row
    source = directory / (name + ".f64")
    source.write_bytes(data)
    pcm = frames = 0
    for mux in ("f64le", "framecrc"):
        a, b = (render(exe, source, rate, channels, graph, threads, mux) for exe in (stock, candidate))
        for status, _, error in (a, b):
            if status:
                raise ValueError(f"{name}/{mux} exited {status}: {error.decode(errors='replace')}")
        if a[1] != b[1]:
            limit = min(len(a[1]), len(b[1]))
            at = next((i for i, (x, y) in enumerate(zip(a[1], b[1])) if x != y), limit)
            raise ValueError(f"{name}/{mux} differs at byte {at} (sizes {len(a[1])}/{len(b[1])})")
        expected, actual = SUMMARY.findall(a[2]), SUMMARY.findall(b[2])
        if not expected or expected != actual:
            raise ValueError(f"{name} report differs: {expected!r} vs {actual!r}")
        fixed, total, _ = expected[-1]
        if correction is not None and bool(int(fixed)) != correction:
            raise ValueError(f"{name}: expected repair={correction}, got {int(fixed)}/{int(total)} samples")
        if mux == "f64le":
            pcm = len(a[1])
            if pcm != 8 * int(total) or pcm != len(data):
                raise ValueError(f"{name} emitted {pcm} of {len(data)} PCM bytes, report {int(total)} samples")
        else:
            frames = sum(line.startswith(b"0,") for line in a[1].splitlines())
    return pcm, frames


def media(stock, samples):
    # Use the original decoder for both filters' input.
    for path, filt in (("filter/hdcd-mix.flac", "adeclick"), ("filter/hdcd.flac", "adeclip")):
        cmd = [stock, "-hide_banner", "-v", "error", "-i", samples / path, "-t", "0.30",
               "-ar", "8000", "-ac", "2", "-c:a", "pcm_f64le", "-f", "f64le", "pipe:1"]
        raw = subprocess.run(cmd, check=True, capture_output=True).stdout
        yield Path(path).stem, 8000, 2, f"{filt}=w=22:m=save", raw, 2, None


def check(stock, candidate, samples=None):
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        rows = list(fixtures())
        if samples:
            rows.extend(media(stock, samples))
        totals = [compare(stock, candidate, directory, row) for row in rows]
        cases = (("adeclick=window=9", b"window"), ("adeclip=hsize=99", b"hsize"),
                 ("adeclick=method=unknown", b"method"))
        for graph, marker in cases:
            a, b = (render(exe, directory / "isolated.f64", 8000, 2, graph, 1, "f64le")
                    for exe in (stock, candidate))
            if not a[0] or a[0] != b[0] or a[1] or b[1] or marker not in a[2] or marker not in b[2]:
                raise ValueError(f"{graph} refusal {a[0]}/{b[0]}")
    print(f"adeclick/adeclip: {len(totals)} graphs, {sum(x for x, _ in totals)} PCM bytes, "
          f"{sum(y for _, y in totals)} FRAMECRC records, detection reports and {len(cases)} refusals matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=Path, help="FFmpeg FATE media directory")
    parser.add_argument("--native", action="store_true", help="compare held AVFrames and timestamps")
    args = parser.parse_args()
    check(args.stock, args.candidate, args.samples)
    if args.native:
        from avfilter.declick.check_api import check as api
        api(args.stock, args.candidate)
