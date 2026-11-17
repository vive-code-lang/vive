"""Compare the registered dynamic smoother's PCM, timestamps and frame ownership."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile


def audio(channels, special):
    data = bytearray()
    for n in range(137):
        for ch in range(channels):
            sample = struct.pack("<d", (math.sin(n * .41 + ch) - math.cos(n * .13 - ch)) * 1.17)
            if n in (0, 1, 12, 13):
                sample = struct.pack("<Q", (int(n % 2 == 0) << 63) | int(n > 2))
            if special and n == 31 + ch:
                patterns = (0x7ff8000000000025, 0xfff0000000000011, 0x7ff0000000000000, 0xfff0000000000000)
                sample = struct.pack("<Q", patterns[ch % len(patterns)])
            data.extend(sample)
    return data


def render(exe, data, channels, rate, graph, mux, auto=True):
    args = [exe, "-nostdin", "-v", "error"]
    if not auto:
        args += ["-noauto_conversion_filters"]
    return subprocess.run([*args, "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-f", mux, "pipe:1"], input=data, capture_output=True)


def check(stock, selected):
    samples = frames = comparisons = 0
    for channels, rate, size, options, special in (
            (1, 48000, 1, "adynamicsmooth", False),
            (2, 44100, 11, "adynamicsmooth=sensitivity=0:basefreq=2", False),
            (2, 192000, 37, "adynamicsmooth=sensitivity=.031:basefreq=437", False),
            (3, 8000, 5, "adynamicsmooth=sensitivity=1000000:basefreq=1000000", False),
            (10, 48000, 13, "adynamicsmooth=sensitivity=.18:basefreq=29:enable='not(between(n,2,5))'", True),
            (2, 32000, 4, "asendcmd=c='0.001 adynamicsmooth@v sensitivity 0.27;0.002 adynamicsmooth@v basefreq 79',"
                          "adynamicsmooth@v=sensitivity=0:basefreq=17", False)):
        data = audio(channels, special)
        graph = f"aformat=sample_fmts=dblp,asetnsamples=n={size}:p=0,{options}"
        for mux in ("f64le", "framecrc"):
            results = [render(exe, data, channels, rate, graph, mux) for exe in (stock, selected)]
            for result in results:
                if result.returncode:
                    raise RuntimeError(result.stderr.decode())
            original, checked = (result.stdout for result in results)
            if original != checked:
                offset = next((i for i, (a, b) in enumerate(zip(original, checked)) if a != b),
                              min(len(original), len(checked)))
                raise ValueError(f"{options}, {channels} channels, {mux}: differ at byte {offset}, "
                                 f"{original[offset:offset+8].hex()} vs {checked[offset:offset+8].hex()}")
            if mux == "f64le":
                if len(original) != len(data) or original == data:
                    raise ValueError(f"{options} produced an unexpected PCM sequence")
                samples += len(original) // 8
            else:
                records = sum(line.startswith(b"0,") for line in original.splitlines())
                if records != (137 + size - 1) // size:
                    raise ValueError(f"{options} produced {records} frame records")
                frames += records
            comparisons += 1
    for graph, auto in (("adynamicsmooth=basefreq=1", True), ("adynamicsmooth=sensitivity=-0.5", True),
                        ("adynamicsmooth", False)):
        results = [render(exe, audio(2, False), 2, 48000, graph, "f64le", auto) for exe in (stock, selected)]
        if not results[0].returncode or results[1].returncode != results[0].returncode or any(r.stdout for r in results):
            raise ValueError(f"{graph}, auto={auto}: expected matching refusal")
    print(f"adynamicsmooth: {comparisons} matching PCM/framecrc outputs, {samples} samples, {frames} frames, 3 refusals")


def check_live(stock, selected):
    from upstream.api_client import build_test_client
    with tempfile.TemporaryDirectory() as tmp:
        traces = []
        for i, exe in enumerate((stock, selected)):
            client = build_test_client(exe.resolve().parent, Path(__file__).resolve().with_name("live.c"),
                                       Path(tmp) / str(i))
            traces.append(subprocess.check_output([client]))
    if len(traces[0]) != 4 * 2 * 5 * 17 * 8 or traces[0] != traces[1]:
        first = next((i for i,(a,b) in enumerate(zip(*traces)) if a != b), None)
        raise ValueError(f"live sample streams differ at byte {first}, lengths {[len(t) for t in traces]}")
    print("adynamicsmooth: four native rounding modes matched through live controls, held/writable buffers and allocation refusal")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("selected", type=Path)
    p.add_argument("--native", action="store_true")
    a = p.parse_args()
    check(a.stock, a.selected)
    if a.native:
        check_live(a.stock, a.selected)
