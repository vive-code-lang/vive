"""Compare FFmpeg 8.1.1's registered sinc source and its checked replacement."""
import argparse
import json
from pathlib import Path
import random
import re
import subprocess

from .build import ROOTS


def graph(exe, options, crc=False, debug=False):
    source = "sinc" + ("=" + options if options else "")
    return subprocess.run(
        [exe, "-nostdin", "-hide_banner", "-loglevel", "debug" if debug else "error",
         "-filter_complex", source + "[out]", "-map", "[out]", "-c:a", "pcm_f32le",
         "-f", "framecrc" if crc else "f32le", "pipe:1"], capture_output=True)


def cases():
    # Default source, all four transfer shapes, equal-length ties, asymmetric
    # prototypes and an explicitly disabled leg carrying an unused tap count.
    yield from ("", "phase=0:n=1", "phase=21:n=1", "phase=100:n=1", "hp=3750",
                "lp=5050", "hp=1000:lp=8500", "hp=8500:lp=1000",
                "hp=600:lp=600:hptaps=32:lptaps=32:n=11",
                "hp=2200:lp=7220:hptaps=74:lptaps=11:r=32000:n=19",
                "hp=9633:lp=1531:hptaps=13:lptaps=46:r=44101:n=13",
                "hptaps=32768:lp=7312:lptaps=16:nb_samples=1")
    # All three attenuation formulas, automatic versus explicit beta, signed
    # zero, the steepest attenuation and upper limit of the explicit tap count.
    for att in ("40", "50", "50.25", "59.999", "60", "120", "180"):
        yield f"lp=7501:sample_rate=44101:att={att}:round=1:nb_samples=119"
    for b in ("-1", "-0", "0", "0.25", "12.7", "96", "256"):
        yield f"hp=1000:lp=6000:beta={b}:r=48000:n=213"
    yield "lp=19999:lptaps=32768:n=8191"
    yield "hp=7999:hptaps=1:n=1"
    yield "lp=0.0000001:round=1"
    yield "lp=2000:beta=256:round=1"
    # The Kaiser realm can overflow for a subnormal nonzero cutoff.
    yield "r=1:lp=1e-45"
    yield "r=1:lp=3e-44:round=1"
    yield "r=1:lp=4e-40:lptaps=7"
    # The output length, selected impulse window and coefficient order change
    # through the minimum, intermediate, linear and maximum phase regimes.
    for phase in ("0", "-0", "0.25", "24.75", "49.99", "50", "50.01", "74.25", "99.5", "100"):
        yield f"hp=2701.375:lp=12931.125:r=44101:hptaps=29:lptaps=48:phase={phase}:n=17"
    yield "lp=1:phase=0"
    yield "r=2147483647:lp=123456789:att=180:round=1:n=51"


def held_cases():
    # Independently varied options and frame divisions, outside the boundary
    # matrix above, including a long prototype and a prime sample rate.
    yield from ("r=17:lp=8:phase=31.25:lptaps=8:n=3",
                "r=48000:hp=12450:lp=1039:att=45.125:round=1:phase=88.375:n=77",
                "r=96001:hp=701.1875:lp=31005.5:hptaps=129:lptaps=31:phase=17.625:n=47",
                "r=28111:hp=127:lp=9576.75:hptaps=16:lptaps=14:beta=2.125:phase=92:n=11",
                "r=63999:hp=8317:beta=91.25:phase=2.5:hptaps=67:n=13",
                "r=65537:lp=10311.375:lptaps=32767:n=2021:phase=50")


def varied_options():
    randomizer = random.Random(0x51C8A11)
    for i in range(85):
        rate = randomizer.choice((1, 143, 997, 32767, 44100, 123457, 2147483647))
        hp, lp = (randomizer.random() * rate * .499 for _ in range(2))
        if i % 5 == 1:
            hp = 0
        if i % 5 == 2:
            lp = 0
        phase = randomizer.choice((0, 50, 100, randomizer.uniform(0, 100)))
        beta = randomizer.choice((-1, -1, -1, 0, 256, randomizer.uniform(0, 256)))
        att = randomizer.uniform(40, 180)
        hp_taps = randomizer.choice((0, 0, 7, 32, 1025))
        lp_taps = randomizer.choice((0, 0, 15, 42, 255))
        frame = randomizer.randrange(11, 540)
        yield (f"r={rate}:hp={hp:.10g}:lp={lp:.10g}:att={att:.10g}:beta={beta:.10g}:"
               f"phase={phase:.10g}:round={i % 2}:hptaps={hp_taps}:lptaps={lp_taps}:n={frame}")
    for cutoff in ("1e-45", "3e-44", "4e-40", "1e-35", "1e-25", "0.4999999999"):
        for suffix in ("", ":round=1", ":phase=11", ":lptaps=7"):
            yield f"r=1:lp={cutoff}{suffix}"


def phase_diagnostic(run):
    return b"\n".join(re.findall(rb"\d+ nPI=[^\r\n]*", run.stderr))


def sweep(stock, candidate):
    by_exit = {}
    for options in varied_options():
        a, b = (graph(exe, options, debug=True) for exe in (stock, candidate))
        if a.returncode != b.returncode:
            raise AssertionError(f"{options}: stock exit {a.returncode}, checked exit {b.returncode}")
        matched(a.stdout, b.stdout, options)
        matched(phase_diagnostic(a), phase_diagnostic(b), f"{options}, phase peak")
        by_exit[b.returncode] = by_exit.get(b.returncode, 0) + 1
    return by_exit


REFUSED = (
    ("r=0", "out of range"), ("nb_samples=0", "out of range"),
    ("phase=100.25", "out of range"), ("phase=nan", "Unable to parse"),
    ("beta=-2", "out of range"), ("beta=257", "out of range"),
    ("att=39", "out of range"), ("att=181", "out of range"),
    ("round=2", "Unable to parse"), ("hptaps=-1", "out of range"),
    ("lptaps=32769", "out of range"), ("lp=-1", "out of range"),
    ("sample_rate=100:hp=50", "filter frequency must be less than 100/2"),
    ("sample_rate=100:lp=51", "filter frequency must be less than 100/2"),
    ("hp=12:lp=52:r=100", "filter frequency must be less than 100/2"),
    ("r=1:lp=0.4999999999", "filter frequency must be less than 1/2"),
)


def matched(a, b, label):
    if a != b:
        pos = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise AssertionError(f"{label}: byte {pos}, stock {a[pos:pos+16].hex()}, "
                             f"checked {b[pos:pos+16].hex()} (lengths {len(a)}, {len(b)})")


def imports(obj):
    run = subprocess.run(["nm", "-u", obj], capture_output=True, check=True, text=True)
    return sorted(s for line in run.stdout.splitlines() if line.split()
                  and (s := line.split()[-1].lstrip("_")).startswith("vive_sinc"))


def check(stock, candidate, report, include_sweep=False):
    obj = Path("libavfilter/asrc_sinc.o")
    expected = sorted("vive_" + root for roots in ROOTS.values() for root in roots)
    linked = imports(candidate.parent / obj)
    assert linked == expected and not imports(stock.parent / obj), linked
    for exe in (stock, candidate):
        args = [exe, "-hide_banner", "-h", "filter=sinc"]
        help_text = subprocess.run(args, check=True, capture_output=True).stdout
        if exe == stock:
            options = help_text
        else:
            matched(options, help_text, "registered filter help")

    data = {"registered_object": str(obj), "checked_imports": linked, "cases": [], "refusals": []}
    for held, matrix in ((False, cases()), (True, held_cases())):
        for options in matrix:
            row = {"options": options, "held": held}
            for crc in (False, True):
                a, b = (graph(exe, options, crc, debug=not crc) for exe in (stock, candidate))
                if a.returncode or b.returncode:
                    raise RuntimeError(f"{options}: {a.returncode}, {b.returncode}\n"
                                       + (a.stderr[-2048:] + b.stderr[-2048:]).decode())
                matched(a.stdout, b.stdout, f"{options}, {'FRAMECRC' if crc else 'F32LE'}")
                if crc:
                    rows = [line.split(b",") for line in b.stdout.splitlines() if line.startswith(b"0,")]
                    assert rows and sum(int(line[4]) for line in rows) == row["pcm_bytes"]
                    row["frames"] = len(rows)
                    row["last_frame_samples"] = int(rows[-1][3])
                else:
                    row["pcm_bytes"] = len(b.stdout)
                    matched(phase_diagnostic(a), phase_diagnostic(b), f"{options}, reported phase peak")
            data["cases"].append(row)
    for options, reason in REFUSED:
        a, b = (graph(exe, options) for exe in (stock, candidate))
        if not a.returncode or b.returncode != a.returncode or a.stdout != b.stdout:
            raise AssertionError(f"{options}: refusal {a.returncode}/{b.returncode}")
        if any(reason.encode() not in run.stderr for run in (a, b)):
            raise AssertionError(f"{options}: {a.stderr.decode()} {b.stderr.decode()}")
        data["refusals"].append({"options": options, "exit": b.returncode, "reason": reason})
    # A one-tap design or a subnormal cutoff can produce NaNs. FFmpeg asserts
    # when a nonlinear-phase transform takes the log of that magnitude.
    data["nan_magnitude_assertions"] = []
    for failure in ("lp=5000:lptaps=1:phase=25", "r=1:lp=1e-45:phase=11",
                    "r=48000:hp=12450:lp=139:att=45.125:round=1:phase=88.375:n=77"):
        a, b = (graph(exe, failure) for exe in (stock, candidate))
        if a.returncode >= 0 or b.returncode != a.returncode or any(
                r.stdout or b"Assertion x >= 0 failed" not in r.stderr for r in (a, b)):
            raise AssertionError(f"{failure}: {a.returncode}/{b.returncode}, {a.stderr!r}/{b.stderr!r}")
        data["nan_magnitude_assertions"].append({"options": failure, "exit": b.returncode})
    if include_sweep:
        data["varied_graphs_by_exit"] = sweep(stock, candidate)
    if report:
        report.write_text(json.dumps(data, indent=2) + "\n")
    print(f"{len(data['cases'])} complete PCM/FRAMECRC pairs, "
          f"{sum(r['pcm_bytes'] for r in data['cases'])} PCM bytes, "
          f"{sum(r['frames'] for r in data['cases'])} frame records, "
          f"{len(REFUSED)} matching option/configuration errors, 3 matching NaN-magnitude assertions, "
          f"and {len(linked)} registered checked imports")
    if include_sweep:
        print(f"{sum(data['varied_graphs_by_exit'].values())} varied graphs matched PCM, exit and phase peak")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--sweep", action="store_true", help="also compare the seeded variation matrix")
    args = parser.parse_args()
    check(args.stock, args.candidate, args.report, args.sweep)
