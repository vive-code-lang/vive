"""Compare the exact registered audio filter outputs under a fixed public API schedule."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.y4m_build import ffmpeg_link


def build_driver(build, output, source="qualify.c", extra_objects=()):
    link = ffmpeg_link(build)
    link[link.index("ffmpeg_g")] = str(output)
    link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    before_output = link.index("-o")
    link[before_output:before_output] = ["-I" + str(build), "-I" + str(build / "src"),
                                        "-I" + str(build.parent / "link"), str(HERE / source),
                                        *map(str, extra_objects)]
    subprocess.run(link, cwd=build, check=True)
    return output


def stream_cases():
    for inputs in (1, 4):
        yield ("amix", "fltp", 1, f"inputs={inputs}:dropout_transition=0", 4, "native", *(["17:4"] * inputs))
    # Once the NaN-weight inputs finish, the finite survivor still holds its original NaN norm.
    yield ("amix", "fltp", 1, "inputs=4:normalize=0:weights=nan -nan 1 -2",
           8, "native", "17:3", "20:3", "81:5", "22:3")
    for fmt, channels in (("fltp", 2), ("dbl", 3)):
        for cpu in ("native", "scalar"):
            yield ("amultiply", fmt, channels, "", 8, cpu, "37:5", "37:5")
    for fmt in ("flt", "fltp", "dbl", "dblp"):
        for cpu in ("native", "scalar"):
            for chans, a, b in ((2, "63:7", "43:5"), (10, "31:6", "73:9"), (1, "0:7", "19:5")):
                yield ("amultiply", fmt, chans, "", 0, cpu, a, b)
            yield ("amix", fmt, 1, "inputs=1", 0, cpu, "48:7")
            yield ("amix", fmt, 2, "inputs=2:duration=shortest", 0, cpu, "37:7", "0:5")
            inputs = ("73:7", "19:3", "103:11")
            for duration, transition, weights, norm in (
                ("longest", "0.0005", "2 -3 0.25", 1),
                ("shortest", "0", "0 -0.5 4", 1),
                ("first", "1", "-2 0.125", 0),
            ):
                options = f"inputs=3:duration={duration}:dropout_transition={transition}:weights={weights}:normalize={norm}"
                yield ("amix", fmt, 10, options, 0, cpu, *inputs)
            for mask in (0, 1, 3):
                yield ("amix", fmt, 2, "inputs=3:dropout_transition=0.001", mask, cpu, *inputs)
            if fmt in ("fltp", "dbl"):
                a, b = "nan(0x1234567890000)", "-nan(0x7654321000000)"
                for weights in (f"{a} 1 2", f"{a} {b} 1", f"{b} {a} 1"):
                    yield ("amix", fmt, 2, "inputs=3:weights=" + weights, 0, cpu, *inputs)


def cases(selection):
    if selection != "rounding":
        for name, fmt, channels, opts, mask, cpu, *feed in stream_cases():
            yield name, fmt, channels, opts, mask, cpu, "stream", *feed
    if selection != "stream":
        for name, options in (("amultiply", ""), ("amix", "inputs=2:normalize=0")):
            for fmt in ("fltp", "dbl"):
                for cpu in ("native", "scalar"):
                    for rounding in ("nearest", "up", "down", "zero"):
                        yield name, fmt, 2, options, 0, cpu, rounding, "47:5", "55:7"


def run_driver(exe, scenarios):
    args = [exe]
    for i, case in enumerate(scenarios):
        if i:
            args.append("--")
        args.extend(map(str, case))
    run = subprocess.run(args, capture_output=True)
    traces = run.stdout.split(b"case\n")[1:]
    if run.returncode or len(traces) != len(scenarios):
        failed = scenarios[min(len(scenarios) - 1, max(0, len(traces) - 1))]
        raise RuntimeError(f"{exe}: {failed}: exit {run.returncode}\n{run.stderr.decode()}")
    return traces


def qualify(stock, selected, tmp, selection):
    tmp.mkdir(parents=True, exist_ok=True)
    scenarios = list(cases(selection))
    drivers = [build_driver(build.resolve(), tmp / name)
               for build, name in ((stock, "stock-api"), (selected, "vive-api"))]
    results = [run_driver(driver, scenarios) for driver in drivers]
    records = samples = 0
    commands = {}
    rounding_samples = {}
    failures = []
    for args, left, right in zip(scenarios, *results):
        name, fmt, channels, options, mask, cpu, rounding, *feed = args
        if left != right:
            if not failures:
                (tmp / "stock.trace").write_bytes(left)
                (tmp / "vive.trace").write_bytes(right)
            a, b = left.splitlines(), right.splitlines()
            row = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            failures.append(f"{args}: frame {row}")
        lines = left.splitlines()
        if not lines or not lines[-1].startswith(b"eof "):
            raise ValueError(f"{args}: incomplete stream")
        rows = [line.split() for line in lines[:-1] if not line.startswith(b"flags ")]
        empty = any(source.startswith("0:") for source in feed)
        if bool(rows) == empty:
            raise ValueError(f"{args}: unexpected frame count {len(rows)}")
        if options == "inputs=3:dropout_transition=0.001":
            commands[fmt, cpu, mask] = [row[-1] for row in rows]
            if mask and commands[fmt, cpu, 0 if mask == 1 else 1] == commands[fmt, cpu, mask]:
                raise ValueError(f"{args}: runtime command did not change samples")
        if rounding != "stream":
            key = (name, fmt, cpu)
            rounding_samples[key, rounding] = [row[-1] for row in rows]
            if rounding == "zero" and cpu == "scalar":
                if len({tuple(rounding_samples[key, side]) for side in ("up", "down", "zero")}) < 2:
                    raise ValueError(f"{args}: stock payload did not exercise directed rounding")
        records += len(rows)
        samples += sum(int(row[5]) * channels for row in rows)
    if failures:
        raise ValueError(f"{len(failures)}/{len(scenarios)} differing graphs; first traces in {tmp}\n" + "\n".join(failures))
    if selection == "all":
        pair = ("amultiply", "dbl", 1, "")
        feed = ("scalar", "stream", "1:1", "1:1")
        padded = run_driver(drivers[0], [(*pair, 0, *feed)])
        limited = run_driver(drivers[1], [(*pair, 16, *feed)])
        if limited != padded:
            raise ValueError("short external buffers changed the live product")
        probe = build_driver(selected.resolve(), tmp / "precision-api", "check_amix_precision.c")
        subprocess.run([probe], check=True)
    print(f"{len(scenarios)} matching public-API graphs, {records} frames, {samples} channel samples, all EOF turns matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path, help="stock FFmpeg build directory")
    p.add_argument("selected", type=Path, help="Vive FFmpeg build directory")
    p.add_argument("--out", type=Path, help="retain native test executables and differing traces")
    p.add_argument("--cases", choices=("all", "stream", "rounding"), default="all")
    a = p.parse_args()
    if a.out:
        qualify(a.stock, a.selected, a.out.resolve(), a.cases)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            qualify(a.stock, a.selected, Path(tmp), a.cases)
