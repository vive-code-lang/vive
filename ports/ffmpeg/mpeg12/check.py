"""Exercise the registered MPEG-1/2 codecs and parser on identical streams."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def compare(builds, program, args):
    results = []
    for build in builds:
        proc = subprocess.run([build / program, "-v", "error", *args], capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"{program} {args}: {proc.stderr.decode(errors='replace')}")
        results.append(proc.stdout)
    if results[0] != results[1]:
        raise SystemExit(f"{program} {args}: different outputs ({len(results[0])} and {len(results[1])} bytes)")
    return results[0]


def source(width, height, subsampling):
    planes = ((width, height), (width // 2, height // subsampling), (width // 2, height // subsampling))
    return bytes(((x + 3*t) * (y + 5*plane) + (x ^ (2*y - t)) + 13*t + 71*plane) & 255
                 for t in range(14) for plane, (w, h) in enumerate(planes)
                 for y in range(h) for x in range(w))


def decode(builds, path):
    for flags in ([], ["-cpuflags", "0"]):
        data = compare(builds, "ffmpeg", [*flags, "-threads", "1", "-flags", "+bitexact", "-i", str(path),
                                           "-map", "0:v:0", "-f", "framemd5", "-"])
        frames = sum(not l.startswith(b"#") for l in data.splitlines())
        if not frames:
            raise AssertionError(f"no decoded frames in {path.name}")
    probe = json.loads(compare(builds, "ffprobe", ["-show_packets", "-show_frames", "-show_streams",
                                                   "-select_streams", "v", "-of", "json", str(path)]))
    if not probe["streams"]:
        raise AssertionError(f"no probed stream in {path.name}")
    return frames


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--sample", type=Path, action="append", default=[])
    a = parser.parse_args()
    builds = a.stock.resolve(), a.candidate.resolve()
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        cases = [
            ("mpeg1video", "yuv420p", 64, 48, ["-bf", "0", "-g", "1"]),
            ("mpeg1video", "yuv420p", 80, 64, ["-bf", "2", "-g", "5"]),
            ("mpeg2video", "yuv420p", 96, 48, ["-bf", "2", "-g", "6", "-intra_vlc", "1"]),
            ("mpeg2video", "yuv422p", 64, 64, ["-bf", "1", "-qmax", "28", "-non_linear_quant", "1",
                                               "-alternate_scan", "1", "-flags", "+ildct+ilme"]),
        ]
        for i, (codec, pixel, w, h, options) in enumerate(cases):
            raw = out / f"{i}.yuv"
            raw.write_bytes(source(w, h, 2 if pixel == "yuv420p" else 1))
            args = ["-f", "rawvideo", "-pix_fmt", pixel, "-s", f"{w}x{h}", "-r", "25", "-i", str(raw),
                    "-threads", "1", "-flags", "+bitexact", "-c:v", codec, "-q:v", "7",
                    *options, "-f", codec, "-"]
            data = compare(builds, "ffmpeg", args)
            stream = out / (f"heldout-{i}.m1v" if codec == "mpeg1video" else f"heldout-{i}.m2v")
            stream.write_bytes(data)
            print(f"{codec} {pixel} {w}x{h}: {len(data)} encoded bytes, {decode(builds, stream)} frames", flush=True)
        for sample in a.sample:
            print(f"{sample.name}: {decode(builds, sample)} frames", flush=True)


if __name__ == "__main__":
    main()
