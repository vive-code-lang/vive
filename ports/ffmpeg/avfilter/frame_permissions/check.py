"""Compare seeded frame access, live mode changes and media bytes."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile


TRANSITION = re.compile(rb"\b(RO|RW) -> (RO|RW)( \(no-op\))?$")


def render(exe, audio, chain, mux):
    args = [exe, "-nostdin", "-nostats", "-hide_banner", "-v", "repeat+verbose", "-filter_threads", "1", "-threads", "1"]
    if audio:
        data = struct.pack("<137h", *range(-68, 69))
        args += ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", "pipe:0", "-af",
                 "asetnsamples=n=1:p=0,aperms@input=rw:seed=1," + chain, "-c:a", "pcm_s16le"]
    else:
        data = bytes(i % 256 for i in range(4 * 137))
        args += ["-f", "rawvideo", "-pixel_format", "gray", "-video_size", "2x2", "-framerate", "25",
                 "-i", "pipe:0", "-vf", "perms@input=rw:seed=1," + chain, "-fps_mode", "passthrough",
                 "-c:v", "rawvideo", "-pix_fmt", "gray", "-threads:v", "1"]
    result = subprocess.run([*args, "-f", mux, "pipe:1"], input=data, capture_output=True)
    return result, data


def decisions(result):
    return [match.groups() for line in result.stderr.splitlines()
            if b"perms@probe" in line.partition(b"]")[0] and (match := TRANSITION.search(line))]


def check(stock, selected):
    outputs = traces = records = refused = 0
    for audio, name, command, rate, raw in ((True, "aperms", "asendcmd", 8000, "s16le"),
                                            (False, "perms", "sendcmd", 25, "rawvideo")):
        probe = f"{name}@probe"
        graphs = [(f"{probe}=mode={mode}:seed=1", mode, 137) for mode in ("none", "ro", "rw", "toggle")]
        for seed in (0, 7, 2309737967, 4294967295):
            graphs.append((f"{probe}=mode=random:seed={seed}", "random", 137))
        graphs.append((f"{probe}=mode=random:seed=42:enable='not(between(n,11,13))'", "random", 134))
        graphs.append((f"{command}=c='{8/rate:.9f} {probe} mode toggle;{47/rate:.9f} {probe} mode random',"
                       f"{probe}=mode=random:seed=251", "live", 137))
        for graph, mode, expected_count in graphs:
            for mux in (raw, "framecrc"):
                expected, data = render(stock, audio, graph, mux)
                actual, _ = render(selected, audio, graph, mux)
                for result in (expected, actual):
                    if result.returncode:
                        raise ValueError(f"{graph}: {result.stderr.decode()}")
                reference, observed = decisions(expected), decisions(actual)
                if reference != observed or len(observed) != expected_count:
                    raise ValueError(f"{graph}: access decisions differ ({len(reference)}, {len(observed)})")
                if expected.stdout != actual.stdout or (mux == raw and actual.stdout != data):
                    raise ValueError(f"{graph}: media changed")
                if mode == "random" and {dst for _, dst, _ in observed} != {b"RW", b"RO"}:
                    raise ValueError(f"{graph}: only one access mode selected")
                for src, dst, noop in observed:
                    if bool(noop) != (src == dst):
                        raise ValueError(f"{graph}: inconsistent no-op trace")
                    if (mode == "none" and src != dst) or (mode == "toggle" and src == dst):
                        raise ValueError(f"{graph}: unexpected unchanged/toggled decision")
                    if mode in ("ro", "rw") and dst.decode().lower() != mode:
                        raise ValueError(f"{graph}: wrong output mode")
                if mux == raw:
                    traces += len(observed)
                else:
                    lines = [line for line in actual.stdout.splitlines() if line.startswith(b"0,")]
                    if len(lines) != 137:
                        raise ValueError(f"{graph}: missing frame records")
                    records += len(lines)
                outputs += 1
        for exe in (stock, selected):
            run, data = render(exe, audio, f"{name}=mode=none", raw)
            if run.returncode or run.stdout != data or not re.search(rb"random seed: 0x[0-9a-f]{8}", run.stderr):
                raise ValueError(f"{name}: unseeded initialization failed")
        for bad in ("mode=unknown", "seed=4294967296"):
            a, b = (render(exe, audio, f"{name}={bad}", raw)[0] for exe in (stock, selected))
            if not a.returncode or a.returncode != b.returncode or a.stdout or b.stdout:
                raise ValueError(f"{name}={bad}: mismatched refusal")
            refused += 1
    print(f"{outputs} exact media/FRAMECRC outputs, {traces} access decisions, {records} frame records, {refused} refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--api", action="store_true", help="test buffer identity and the allocation refusal")
    args = parser.parse_args()
    check(args.stock, args.selected)
    if args.api:
        from avfilter.linked_tests import linked_tests
        source = Path(__file__).resolve().with_name("check_frame.c")
        with tempfile.TemporaryDirectory() as tmp:
            observed = []
            for exe in (args.stock, args.selected):
                binary, = linked_tests(exe.resolve().parent, Path(tmp), [source])
                observed.append(subprocess.check_output([binary], text=True).splitlines())
            if observed[0][:-1] != observed[1][:-1] or observed[1][-1] != "refusal released input: 1":
                raise ValueError(f"different successful frame ownership or leaked refused input: {observed}")
            print(f"{len(observed[0])-1} matching ownership paths; stock {observed[0][-1]}, Vive {observed[1][-1]}")
