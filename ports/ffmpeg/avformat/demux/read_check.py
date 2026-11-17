"""Compare av_read_frame queue, parser, timestamp, side-data and ownership histories."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, output, objects):
    cmd = client_link(build)
    src = (build / "src").resolve()
    i = cmd.index("ffprobe_g")
    cmd[i:i + 1] = [output, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "read_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    return output


def compare(probes, arguments, out, label):
    rows = [subprocess.check_output([exe, *arguments]) for exe in probes]
    if rows[0] != rows[1]:
        for row, name in zip(rows, ("stock", "surface"), strict=True):
            (out / f"{label}-{name}.trace").write_bytes(row)
        at = next((i for i, (a, b) in enumerate(zip(*rows)) if a != b), min(map(len, rows)))
        raise ValueError(f"{label} differs at byte {at}; inspect the two traces in {out}")
    return rows[0]


def check(stock, candidate, out, objects, samples):
    out.mkdir(parents=True, exist_ok=True)
    probes = [client(stock, out / "stock-read", ()),
              client(stock if objects else candidate, out / "surface-read", objects)]
    synthesized = out / "frames.mp2"
    subprocess.run([stock / "ffmpeg", "-nostdin", "-y", "-v", "error", "-f", "s16le", "-ar", "44100",
                    "-ac", "1", "-i", "pipe:0", "-c:a", "mp2", "-b:a", "64k", "-f", "mp2", synthesized],
                   input=bytes(range(128)) * 107, check=True)
    rows = compare(probes, [synthesized], out, "reader")
    (out / "reader.trace").write_bytes(rows)
    print(f"{rows.count(b'case ')} packet-reader histories matched, including "
          f"{rows.count(b'result ')} public reads")
    files = [synthesized]
    if samples:
        files.extend(samples / name for name in (
            "mpegts/h264small.ts", "ogg/bear.ogv", "mkv/xiph_lacing.mka",
            "asf/bug821-2.asf", "filter/out-of-phase-1000hz.flac", "lossless-audio/inside.m4a",
            "pva/PVA_test-partial.pva", "audiomatch/square3.mp3",
        ))
    total = 0
    for path in files:
        for genpts in (0, 1):
            result = compare(probes, ["media", path, str(genpts)], out, f"{path.stem}-{genpts}")
            count = int(result.rsplit(b"read ", 1)[1])
            if count <= 0:
                raise ValueError(f"stock produced no packets for {path}")
            total += count
    print(f"{len(files)} media inputs, native and generated PTS: {total} packet payloads and side data matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", type=Path, action="append", default=[])
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [o.resolve() for o in args.object], args.samples.resolve() if args.samples else None)
