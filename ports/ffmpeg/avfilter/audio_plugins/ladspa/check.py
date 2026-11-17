"""Compare the registered LADSPA host to stock FFmpeg with a real shared plugin."""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avfilter.linked_tests import linked_tests

TESTS = HERE / "tests"
LABELS = ("echo", "separate", "required", "refuse_second", "split", "swap", "meter", "tone", "delay_split")


def build_plugin(stock, directory, include):
    plugin = directory / "vive_ladspa_test.so"
    other = directory / "no_descriptor.so"
    rule = (".PHONY: ladspa-fixture\nladspa-fixture:\n"
            "\t$(CC) $(CCFLAGS) -fPIC -shared $(FIXTURE_INCLUDE) -o \"$(PLUGIN)\" \"$(SOURCE)\"\n"
            "\t$(CC) $(CCFLAGS) -fPIC -shared $(FIXTURE_INCLUDE) -Dladspa_descriptor=other "
            "-o \"$(OTHER)\" \"$(SOURCE)\"\n")
    subprocess.run(["make", "-s", "-C", stock.resolve().parent, "-f", "Makefile", "-f", "-",
                    f"PLUGIN={plugin}", f"OTHER={other}", f"SOURCE={TESTS / 'plugin.c'}",
                    f"FIXTURE_INCLUDE=-I{include}" if include else "FIXTURE_INCLUDE=", "ladspa-fixture"],
                   input=rule, text=True, check=True)
    return plugin, other


def encode(values):
    return b"".join(struct.pack("<f", x) for frame in values for x in frame)


def signal(count, channels):
    return [[((n * 7 + n // 9 + c * 23) % 127 - 63) / 64 for c in range(channels)]
            for n in range(count)]


def render(exe, graph, samples, channels, fmt, env, *, nchunks=None, auto=True):
    cmd = [exe, "-nostdin", "-v", "verbose", "-filter_threads", "1", "-filter_complex_threads", "1"]
    if not auto:
        cmd += ["-noauto_conversion_filters"]
    if channels:
        cmd += ["-f", "f32le", "-ar", "8000", "-ac", str(channels), "-i", "pipe:0", "-af", graph]
    else:
        cmd += ["-filter_complex", graph + "[signal]", "-map", "[signal]"]
    if nchunks is not None:
        cmd += ["-frames:a", str(nchunks)]
    return subprocess.run([*cmd, "-c:a", "pcm_f32le", "-f", fmt, "pipe:1"],
                          input=encode(samples), capture_output=True, env=env)


def check(stock, candidate, directory, include):
    plugin, no_descriptor = build_plugin(stock, directory, include)
    env = os.environ | {"LADSPA_PATH": str(directory / "empty") + os.pathsep + str(directory)}
    base = f"ladspa=file={plugin}"
    cases = []

    def effect(label, channels, count, block, expected, *, options="", suffix=""):
        data = signal(count, channels)
        graph = f"asetnsamples=n={block}:p=0,{base}:p={label}{options}{suffix}"
        cases.append((graph, data, channels, expected(data), None))

    for channels, label in ((1, "echo"), (2, "separate"), (6, "echo"), (10, "separate")):
        effect(label, channels, 97, 11, lambda data: [[x * 1.5 for x in frame] for frame in data],
               options=":c=c0=1.5")
    effect("required", 1, 91, 7, lambda data: [[frame[0] / 2] for frame in data], options=":c=0.5")
    effect("split", 1, 61, 9, lambda data: [[left / 2, -left] for left, in data])
    effect("swap", 2, 91, 16, lambda data: [[right, left] for left, right in data])
    effect("meter", 1, 61, 9, lambda data: data)
    effect("echo", 2, 91, 7, lambda data: [[0, 0]] * 18 + data[:-18], options=":c=1|18")
    for delay, count, block in ((3, 91, 17), (23, 97, 5), (2053, 3101, 17)):
        effect("echo", 2, count, block, lambda data: data,
               options=f":latency=1:c=c1={delay}|c0=1")
    # Source frames always contain n samples, including the frame straddling duration.
    hints = [-2, 6, 0, 2, 4, 2, 4, 8, 0, 1, 100, 440]
    for options, frames, count, table in [
        ("n=1024", 1, 1024, hints),
        ("s=1000:n=7:d=0.015", None, 21, hints),
        ("s=1000:n=7:d=0", None, 0, hints),
        ("s=48000:n=11:c=c0=-1|c1=5", 3, 33, [-1, 5, *hints[2:]]),
    ]:
        graph = f"ladspa=f=vive_ladspa_test:p=tone:{options}"
        cases.append((graph, [], 0, [[table[i % len(table)], i] for i in range(count)], frames))

    records = rendered = samples_written = 0
    for graph, data, channels, expected, limit in cases:
        for fmt in ("f32le", "framecrc"):
            a, b = (render(exe, graph, data, channels, fmt, env, nchunks=limit) for exe in (stock, candidate))
            if a.returncode or b.returncode or a.stdout != b.stdout:
                raise ValueError(f"{graph}, {fmt}: status {a.returncode}/{b.returncode}, bytes "
                                 f"{len(a.stdout)}/{len(b.stdout)}\n{a.stderr.decode()}\n{b.stderr.decode()}")
            if fmt == "f32le":
                wanted = encode(expected)
                if a.stdout != wanted:
                    pos = next((i for i, (x, y) in enumerate(zip(a.stdout, wanted)) if x != y),
                               min(len(a.stdout), len(wanted)))
                    raise ValueError(f"{graph}: first PCM mismatch at byte {pos}; "
                                     f"{len(a.stdout)} bytes, expected {len(wanted)}")
                samples_written += len(a.stdout) // 4
            else:
                records += sum(line.startswith(b"0,") for line in a.stdout.splitlines())
            rendered += 1

    # Help and plugin enumeration end during graph initialization.
    for graph, markers in ((base, LABELS), (base + ":p=tone:c=help", ("Minimum", "Maximum", "Log high", "Concert A")),
                           (base + ":p=split:c=help", ("does not have any input controls",))):
        a, b = (render(exe, graph, [], 0, "framecrc", env, nchunks=1) for exe in (stock, candidate))
        if a.returncode != b.returncode or a.stdout != b.stdout or any(
                text.encode() not in r.stderr for text in markers for r in (a, b)):
            raise ValueError(f"{graph}: listing differs\n{a.stderr.decode()}\n{b.stderr.decode()}")

    refusals = [("ladspa", b"No plugin name", True),
                (f"ladspa=f={directory}/missing.so:p=missing", b"Failed to load", True),
                (f"ladspa=f={no_descriptor}:p=absent", b"Could not find ladspa_descriptor", True),
                (base + ":p=absent", b"Could not find plugin", True),
                (base + ":p=required", b"must be set", True),
                (base + ":p=echo:c=oops", b"Invalid syntax", True),
                (base + ":p=echo:c=0.499", b"below lower boundary", True),
                (base + ":p=echo:c=2.01", b"above upper boundary", True),
                (base + ":p=echo:c=c2=1", b"is out of range", True),
                (base + ":p=echo", b"conversion", False)]
    for graph, diag, auto in refusals:
        a, b = (render(exe, graph, [[0.0]], 1, "framecrc", env, auto=auto) for exe in (stock, candidate))
        if a.returncode <= 0 or a.returncode != b.returncode or a.stdout != b.stdout or any(
                diag not in r.stderr for r in (a, b)):
            raise ValueError(f"{graph}: refusal {a.returncode}/{b.returncode}\n{a.stderr.decode()}\n{b.stderr.decode()}")

    # Stock 8.1.1 sends a stereo padding frame to a mono input and aborts
    # while draining this plugin. Check the filtered signal and clock directly.
    data = signal(17, 1)
    graph = f"asetnsamples=n=7:p=0,{base}:p=delay_split:l=1"
    pcm = render(candidate, graph, data, 1, "f32le", env)
    pcm.check_returncode()
    if pcm.stdout != encode([[x, -x] for x, in data]):
        raise ValueError("the stereo latency tail differs from the 17-sample source")
    timeline = render(candidate, graph, data, 1, "framecrc", env)
    timeline.check_returncode()
    pts = 0
    for row in timeline.stdout.splitlines():
        if row.startswith(b"0,"):
            _, dts, stamp, duration, size, _ = row.split(b",")
            if int(stamp) != pts or int(dts) != pts or int(size) != int(duration) * 8:
                raise ValueError(f"misplaced stereo tail: {row}")
            pts += int(duration)
    if pts != len(data):
        raise ValueError(f"asymmetric latency emitted {pts} samples instead of {len(data)}")

    observations = []
    for exe in (stock, candidate):
        client, = linked_tests(exe.resolve().parent, directory, [TESTS / "lifetime.c"])
        observations.append(subprocess.check_output([client, plugin], env=env))
    if observations[0] != observations[1]:
        raise ValueError("runtime control changes, handle cleanup or writable/shared frames differ")
    print(f"{rendered} equal PCM/FRAMECRC outputs ({samples_written} binary32 samples, {records} frame records), "
          f"3 plugin/help listings, {len(refusals)} refusals, 17 checked-only stereo latency samples; " + observations[0].decode().splitlines()[-1])


def sdk_free(exe):
    listing = subprocess.check_output([exe, "-hide_banner", "-filters"], text=True)
    if any(re.search(r"^\s*[.TSC]+\s+ladspa\s", line) for line in listing.splitlines()):
        raise ValueError("the SDK-free executable registered ladspa")
    print("SDK-free executable lists no LADSPA filter")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sdk-include", type=Path, help="directory containing the LADSPA SDK header")
    parser.add_argument("--without-sdk", type=Path, help="an executable configured without LADSPA")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(args.stock, args.candidate, Path(work), args.sdk_include)
    if args.without_sdk:
        sdk_free(args.without_sdk)
