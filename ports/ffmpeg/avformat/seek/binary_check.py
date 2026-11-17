"""Compare the binary timestamp seeker's callback, log, AVIO and cursor histories."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, path, objects):
    cmd = client_link(build)
    i = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    cmd[i:i + 1] = [path, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "binary_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    return path


def check(stock, candidate, out, objects=(), samples=None):
    out.mkdir(parents=True, exist_ok=True)
    clients = [client(stock, out / "stock-binary", ()),
               client(stock if objects else candidate, out / "surface-binary", objects)]
    reference, checked = (subprocess.check_output([exe]) for exe in clients)
    old, new = (data.split(b"case ")[1:] for data in (reference, checked))
    if len(old) != len(new):
        raise ValueError(f"stock completed {len(old)} histories; Surface completed {len(new)}")
    for a, b in zip(old, new, strict=True):
        if a != b:
            (out / "stock-difference.txt").write_bytes(a)
            (out / "surface-difference.txt").write_bytes(b)
            raise ValueError(f"seek history differs in {a.splitlines()[0].decode()}; see {out}")
    assert b"noc:2" in reference and b"read_timestamp() failed in the middle" in reference
    print(f"{len(old)} binary seek histories matched, including {reference.count(b'read ')} timestamp "
          f"and {reference.count(b'io ')} AVIO callbacks")

    if samples:
        media_cases(stock, clients, samples, out)


def media_cases(stock, clients, samples, out):
    # With the trailer index omitted NUT searches for its own syncpoint timestamps.
    nut = out / "unindexed.nut"
    subprocess.run([stock / "ffmpeg", "-v", "error", "-y", "-f", "s16le", "-ar", "48000",
                    "-ac", "1", "-i", "pipe:0", "-c:a", "copy", "-write_index", "0", "-f", "nut", nut],
                   input=bytes(range(256)) * 2048, check=True)
    files = [samples / name for name in ("ogg/bear.ogv", "asf/bug821-2.asf",
             "real/G2_with_SVT_320_240.rm", "mpegps/pcm_aud.mpg", "mpegts/h264small.ts",
             "filter/out-of-phase-1000hz.flac", "pva/PVA_test-partial.pva", "nuv/Today.nuv")]
    totals = [0, 0, 0, 0]
    for path in [*files, nut]:
        old, new = (subprocess.check_output([exe, path]) for exe in clients)
        if old != new:
            (out / "stock-media.trace").write_bytes(old)
            (out / "surface-media.trace").write_bytes(new)
            raise ValueError(f"seek/read trace differs in {path}")
        counts = [int(n) for n in old.rsplit(b"\ncoverage ", 1)[1].split()]
        assert counts[2] and counts[3], (path, counts)
        totals = [a + b for a, b in zip(totals, counts, strict=True)]
        print(f"{path.name}: {counts[0]} binary seeks, {counts[1]} timestamp searches, "
              f"{counts[2]} successful public seeks, {counts[3]} packets")
    assert totals[0] and totals[1], totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="official FATE samples for seek/read comparisons")
    parser.add_argument("--object", action="append", default=[], type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [item.resolve() for item in args.object], args.samples.resolve() if args.samples else None)
