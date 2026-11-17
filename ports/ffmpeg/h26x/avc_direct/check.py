"""Compare the direct predictor and B-picture streams with FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check(stock, candidate, archive, streams):
    stock, candidate, archive = stock.resolve(), candidate.resolve(), archive.resolve()
    probe = stock / "avc-direct-check"
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "service_check.mk", probe.name,
                    "CHECK_OUT=" + probe.name, "CHECK_SOURCE=" + str(HERE / "direct_check.c"),
                    "CHECK_LIB=" + str(archive)], cwd=stock, check=True)
    subprocess.run([probe], check=True)
    frames = {}
    for source in streams:
        data = source.read_bytes()
        records = []
        for build in (stock, candidate):
            meta = subprocess.run([build / "ffprobe", "-v", "error", "-f", "h264", "-show_entries",
                                   "frame=pict_type,interlaced_frame,top_field_first", "-of", "json", "pipe:0"],
                                  input=data, check=True, capture_output=True)
            records.append(json.loads(meta.stdout)["frames"])
        if records[0] != records[1] or not records[0]:
            raise ValueError(f"Frame metadata differs or is empty for {source}")
        frames[source.name] = {"frames": len(records[0]),
                               "B": sum(f["pict_type"] == "B" for f in records[0])}
        for threads in (1, 4):
            checksums = [subprocess.run([b / "ffmpeg", "-v", "error", "-threads", str(threads),
                                        "-f", "h264", "-i", "pipe:0", "-map", "0:v:0",
                                        "-fps_mode", "passthrough", "-f", "framecrc", "pipe:1"],
                                       input=data, capture_output=True, check=True).stdout for b in (stock, candidate)]
            if checksums[0] != checksums[1] or not checksums[0]:
                raise ValueError(f"Decoded planes differ for {source} at {threads} threads")
    if streams and not any(row["B"] for row in frames.values()):
        raise ValueError("Supply at least one B-picture stream to exercise the decoder")
    return frames


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("streams", nargs="*", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock, args.candidate, args.archive, args.streams), sort_keys=True))
