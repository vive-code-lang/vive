"""Compare duration estimates, read/seek histories and subsequent packets with stock FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, out, stock, objects):
    src = (build / "src").resolve()
    cmd = client_link(build)
    compile = ["-std=c17", "-O3", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avformat", "-D_GNU_SOURCE",
               "-D_DARWIN_C_SOURCE", "-D_FILE_OFFSET_BITS=64", "-Wno-switch",
               "-Wno-implicit-const-int-float-conversion", "-Wno-shift-op-parentheses",
               "-I", build, "-I", src, "-I", src / "compat/stdbit"]
    if stock:
        # The original is private to demux.c. Expose only that static entry in a
        # separately compiled untouched copy of the configured original unit.
        origin = out.parent / "original-duration.c"
        origin.write_text('#include "libavformat/demux.c"\n'
                          'void test_original_estimate(AVFormatContext *s, int64_t pos) { estimate_timings(s, pos); }\n')
        compile += ["-DVIVE_DURATION_ORACLE", origin]
    i = cmd.index("ffprobe_g")
    cmd[i:i + 1] = [out, *compile, HERE / "duration_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    return out


def check(stock, candidate, out, objects, samples):
    out.mkdir(parents=True, exist_ok=True)
    probes = [client(stock, out / "stock-duration", True, ()),
              client(stock if objects else candidate, out / "surface-duration", False, objects)]

    def compare(args, label):
        results = [subprocess.check_output([exe, *args]) for exe in probes]
        if results[0] != results[1]:
            for tag, data in zip(("stock", "surface"), results, strict=True):
                (out / f"{label}-{tag}.trace").write_bytes(data)
            at = next((i for i, (a, b) in enumerate(zip(*results)) if a != b), min(map(len, results)))
            raise ValueError(f"{label} duration trace differs at byte {at}. See {out}")
        return results[0]

    trace = compare([], "estimates")
    (out / "estimates.trace").write_bytes(trace)
    print(f"{trace.count(b'case ')} original duration histories matched, "
          f"including {trace.count(b'packet at=')} packet reads and {trace.count(b'seek ')} seeks")
    if samples:
        paths = ("mpegps/pcm_aud.mpg", "mpegts/h264small.ts", "mpegts/pmtchange.ts",
                 "lossless-audio/inside.m4a", "ogg/bear.ogv", "asf/bug821-2.asf")
        packets = 0
        for name in paths:
            for budget, skip in [(0, 0), (60000, 0), (0, 1)]:
                label = f"{Path(name).name}-{budget}-{skip}"
                row = compare([samples / name, str(budget), str(skip)], label)
                got = row.count(b"read 0\n")
                if not got: raise ValueError(f"stock returned no packet for {label}")
                packets += got
        print(f"{len(paths)} media inputs and three tail-probe settings matched, including {packets} packets")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--object", action="append", type=Path, default=[])
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [o.resolve() for o in args.object], args.samples.resolve() if args.samples else None)
