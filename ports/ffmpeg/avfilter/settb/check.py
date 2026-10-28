"""Compare the registered time-base filters on the FFmpeg FATE media over files and pipes."""
import argparse
from pathlib import Path
import subprocess


def render(exe, source, expr, pipe, raw):
    video = source.suffix == ".h264"
    stream, filt = ("v", "settb") if video else ("a", "asettb")
    argv = [exe, "-nostdin", "-v", "error", "-threads", "1", "-filter_threads", "1"]
    if video:
        argv += ["-f", "h264"]
    argv += ["-i", "pipe:0" if pipe else source, "-map", f"0:{stream}:0",
             "-" + stream + "f", filt + "=" + expr, "-threads", "1",
             "-enc_time_base", "filter", f"-frames:{stream}", "4"]
    if video:
        argv += ["-fps_mode", "passthrough"]
    fmt = ("rawvideo" if video else "s16le") if raw else "framecrc"
    return subprocess.run([*argv, "-f", fmt, "pipe:1"],
                          input=source.read_bytes() if pipe else None, capture_output=True)


def check(stock, selected, samples):
    for sample in ("h264/intra_refresh.h264", "wav/200828-005.wav"):
        source = samples / sample
        for expr in ("intb", "AVTB", "1/1000"):
            pairs = []
            for raw in (False, True):
                expected = render(stock, source, expr, False, raw)
                expected.check_returncode()
                if raw:
                    if not expected.stdout:
                        raise ValueError(f"{sample}: empty decoded payload")
                else:
                    rows = [r for r in expected.stdout.splitlines() if r.startswith(b"0,")]
                    if len(rows) != 4:
                        raise ValueError(f"{sample}: expected four frame records, got {len(rows)}")
                for exe, pipe in ((stock, True), (selected, False), (selected, True)):
                    observed = render(exe, source, expr, pipe, raw)
                    observed.check_returncode()
                    if observed.stdout != expected.stdout:
                        raise ValueError(f"{sample}: {exe}, expr={expr}, pipe={pipe}, raw={raw}")
                pairs.append(len(expected.stdout))
            print(f"{sample} {expr}: four frame records ({pairs[0]} bytes), {pairs[1]} decoded bytes")
        for expr in ("0", "unknown_timebase"):
            for pipe in (False, True):
                baseline, checked = (render(exe, source, expr, pipe, False) for exe in (stock, selected))
                if baseline.returncode == 0 or checked.returncode != baseline.returncode or checked.stdout != baseline.stdout:
                    raise ValueError(f"{sample}: invalid expression {expr!r}, pipe={pipe}")
            print(f"{sample} {expr}: matching error {baseline.returncode}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("samples", type=Path)
    args = p.parse_args()
    check(args.stock, args.selected, args.samples)
