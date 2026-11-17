"""Compare the registered audio sources to FFmpeg 8.1.1 through public filter graphs."""
import argparse
from pathlib import Path
import subprocess


def render(exe, source, fmt, limit, checksums=False, autoconvert=True):
    muxer = "framecrc" if checksums else fmt
    return subprocess.run([exe, "-nostdin", "-v", "warning", "-filter_complex_threads", "1",
                           *([] if autoconvert else ["-noauto_conversion_filters"]),
                           "-filter_complex", source + "[out]", "-map", "[out]",
                           *(["-frames:a", str(limit)] if limit is not None else []),
                           "-c:a", "pcm_" + fmt, "-f", muxer, "pipe:1"], capture_output=True)


def cases():
    yield "sine", "s16le", 4
    yield "sine=f=0:r=22050:b=0.5:d=0.003", "s16le", None
    yield "sine=f=1401.625:r=997:b=2.5:d=2.031:samples_per_frame='if(mod(n,2),3,37)'", "s16le", None
    yield "sine=f=0.0078125:r=44100:d=0.041:samples_per_frame='if(n,57,-3)'", "s16le", None
    yield "sine=f=439.123456:r=44101:b=0.333:d=1.048:samples_per_frame=511", "s16le", None
    yield "sine=f=1e240:r=32767:samples_per_frame=19", "s16le", 2
    yield "sine=r=15:d=0.000001:samples_per_frame=1", "s16le", 4
    for layout, fmt in (("mono", "u8"), ("stereo", "s16le"), ("5.1", "f64le")):
        yield f"anullsrc=cl={layout}:r=8000:n=19:d=0.009", fmt, None
    yield "anullsrc=r=44101:n=11", "u8", 3
    yield "anullsrc=d=0:n=7", "u8", None
    for color in ("white", "pink", "blue", "brown", "violet", "velvet"):
        for size, amp in ((1, "0"), (17, "0.7"), (256, "1")):
            yield f"anoisesrc=c={color}:s=4294967295:r=4096:n={size}:a={amp}:d=0.144:density=0.45", "f64le", None
    for density in (0, 1):
        yield f"anoisesrc=c=velvet:s=47:r=2048:n=39:density={density}", "f64le", 5
    for amplitude, density in (("0.7", "-0.0"), ("-0.0", "0.5")):
        yield f"anoisesrc=c=velvet:s=3:n=41:a={amplitude}:density={density}", "f64le", 3
    yield "anoisesrc=s=42:r=15:d=0.000001", "f64le", None
    yield "anoisesrc=s=42:r=2147483647:d=5000000000:n=17", "f64le", 2


def check(stock, selected):
    outputs = records = 0
    for source, fmt, limit in cases():
        for checksums in (False, True):
            a, b = (render(exe, source, fmt, limit, checksums) for exe in (stock, selected))
            for run in (a, b):
                if run.returncode:
                    raise RuntimeError(f"{source}: {run.stderr.decode()}")
            if a.stdout != b.stdout:
                pos = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y),
                           min(len(a.stdout), len(b.stdout)))
                raise ValueError(f"{source}, {fmt}, FRAMECRC={checksums}: mismatch at byte {pos}: "
                                 f"{a.stdout[pos:pos+8].hex()} vs {b.stdout[pos:pos+8].hex()}")
            if "if(n,57,-3)" in source:
                for result in (a, b):
                    if result.stderr.count(b"defaulting to 1024") != 1:
                        raise ValueError(f"{source}: lost frame-size fallback warning")
            if checksums:
                records += sum(line.startswith(b"0,") for line in b.stdout.splitlines())
            outputs += 1
    for source in ("sine=samples_per_frame='unknown_variable'", "anullsrc=n=0", "anoisesrc=c=77"):
        a, b = (render(exe, source, "s16le", 1) for exe in (stock, selected))
        if not a.returncode or b.returncode != a.returncode or b.stdout != a.stdout:
            raise ValueError(f"{source}: refusal differs")
    for source, fmt in (("sine", "f64le"), ("anoisesrc=s=0", "s16le")):
        a, b = (render(exe, source, fmt, 1, autoconvert=False) for exe in (stock, selected))
        if not a.returncode or b.returncode != a.returncode or b.stdout != a.stdout:
            raise ValueError(f"{source}: refused PCM format {fmt} differs")
    for exe in (stock, selected):
        run = render(exe, "anoisesrc=c=pink:r=8000:n=37:d=0.01", "f64le", None)
        if run.returncode or len(run.stdout) != 80 * 8 or not any(run.stdout):
            raise ValueError(f"{exe}: unexpected unseeded output")
    print(f"{outputs} equal PCM/FRAMECRC outputs, {records} matching frame records, "
          "5 option/format refusals, and unseeded output length matched")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stock", type=Path)
    args.add_argument("selected", type=Path)
    options = args.parse_args()
    check(options.stock, options.selected)
