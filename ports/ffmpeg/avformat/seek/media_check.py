"""Compare public seeks, flushes and subsequent real packets on individual demuxers."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.seek.index_check import client

SAMPLES = (
    "caf/opus.caf", "lossless-audio/inside.m4a", "mkv/xiph_lacing.mka", "ogg/bear.ogv",
    "msrle/Search-RLE.avi", "asf/bug821-2.asf", "flv/streamloop.flv", "mpegts/h264small.ts",
    "filter/out-of-phase-1000hz.flac", "audiomatch/square3.mp3", "lossless-audio/NoLegacy-cut.ape",
    "bink/binkaudio_rdft.bik", "wav/FLCL_Ending_My-short.wav",
)


def check(stock, candidate, out, samples, objects=()):
    out.mkdir(exist_ok=True, parents=True)
    probes = [client(build, out / (name + "-media"), HERE / "media_probe.c", linked)
              for name, build, linked in (("stock", stock, ()), ("surface", stock if objects else candidate, objects))]
    count = seeks = packets = 0
    for path in SAMPLES:
        source = samples / path
        # FFmpeg's pipe protocol always marks its AVIO as nonseekable. Supply
        # identical read boundaries so a buffered backward seek has the same
        # available bytes in both processes, independent of pipe scheduling.
        for block in (0, 521, 32768):
            rows = []
            for probe in probes:
                with source.open("rb") as stream:
                    args = [probe, "pipe:0", str(block)] if block else [probe, source]
                    rows.append(subprocess.run(args, stdin=stream, capture_output=True))
            a, b = rows
            if (a.returncode, a.stdout) != (b.returncode, b.stdout):
                for name, row in zip(("stock", "surface"), rows):
                    (out / f"{source.name}-{block}-{name}.trace").write_bytes(row.stdout)
                offset = next((n for n, pair in enumerate(zip(a.stdout, b.stdout)) if pair[0] != pair[1]),
                              min(len(a.stdout), len(b.stdout)))
                raise ValueError((path, block, a.returncode, b.returncode, offset))
            if a.returncode:
                if not block:
                    raise ValueError((path, a.stdout, a.stderr))
                continue
            last = a.stdout.rsplit(b"\nsummary ", 1)[1]
            ns, success, np = map(int, last.split())
            assert ns > 0 and (block or np > 0), (path, ns, success, np)
            seeks += ns
            packets += np
            count += 1
    print(f"{len(SAMPLES)} original FATE media files, {count} file/pipe histories, {seeks} public seeks "
          f"and {packets} subsequent packets matched byte for byte")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--object", action="append", default=[], type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(), args.samples.resolve(),
          [x.resolve() for x in args.object])
