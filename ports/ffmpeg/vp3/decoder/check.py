"""Registered VP3, VP4 and Theora frame, reconfiguration, thread-copy and failure differential."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.video_decoder_check import Tape, client, compare
from vp3.theora.check import parts

SAMPLES = (
    ("vp3/vp31.avi", b"VP31"), ("vp4/KTkvw8dg1J8.avi", b"VP40"),
    ("vp3/offset_test.ogv", None), ("vp3/coeff_level64.mkv", None),
)


def chroma_sources(encoder, directory):
    # The FATE clips are 4:2:0. Independently encode moving textured regions so
    # two-row and full-resolution chroma motion use their own live bitstreams.
    width, height = 98, 66
    for name, shift in (("yuv422p", 1), ("yuv444p", 0)):
        raw = bytearray()
        for t in range(12):
            for plane in range(3):
                plane_width = width >> (shift if plane else 0)
                for y in range(height):
                    for x in range(plane_width):
                        dx = t if y < height // 2 else -2 * t
                        dy = 2 * t if x < plane_width // 2 else -t
                        a, b = x + dx, y + dy
                        raw.append((a * 19 + b * 7 + ((a ^ b) * (plane + 2))) & 255)
        path = directory / ("generated-" + name + ".ogv")
        subprocess.run([encoder, "-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", name,
                        "-s", f"{width}x{height}", "-r", "12", "-i", "pipe:0",
                        "-c:v", "libtheora", "-q:v", "6", "-g", "6", "-pix_fmt", name, path],
                       input=raw, check=True)
        yield path, None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples", "work"):
        ap.add_argument("--" + name, required=True, type=Path)
    ap.add_argument("--reference-encoder", type=Path, help="FFmpeg with libtheora for generated 4:2:2 and 4:4:4 streams")
    a = ap.parse_args()
    w = a.work.resolve(); w.mkdir(parents=True, exist_ok=True)
    programs = [client(build.resolve(), w / n) for n, build in (("stock", a.stock), ("checked", a.checked))]
    rows = []
    sources = [(a.samples / name, tag) for name, tag in SAMPLES]
    if a.reference_encoder:
        sources.extend(chroma_sources(a.reference_encoder, w))
    for sample, tag in sources:
        name = sample.stem
        path = w / (name + ".tape")
        subprocess.run([programs[0], "dump", sample, path], capture_output=True, check=True)
        tape = Tape.read(path)
        opts = {"VIVE_VIDEO_TAG": format(int.from_bytes(tag, "little"), "x")} if tag else {}
        def check(label, packets=None, **more):
            run_path = path if packets is None else tape.write(w / (name + "-" + label + ".tape"), packets)
            return compare(name + "-" + label, programs, run_path, w, count=len(tape.packets if packets is None else packets),
                           **(opts | more))
        for threads in (1, 4):
            rows.append(check("threads-" + str(threads), VIVE_VIDEO_THREADS=str(threads)))
        rows.append(check("skip-nonkey", VIVE_VIDEO_DISCARD="32"))
        frames = tape.packets[:5]
        rows.append(check("flush", frames + frames, flush=len(frames)))
        rows.append(check("allocation-retry", frames + frames, fault=2, refusal=True))
        flag, first = frames[0]
        rows.append(check("short-key-retry", [(flag, first[:1])] + frames))
        if len(frames) > 1:
            flag, delta = frames[1]
            rows.append(check("short-inter-retry", [frames[0], (flag, delta[:max(1, len(delta) // 4)])] + frames))

        if not tag:
            identity, comment, config = parts(tape.header[16:])
            rows.append(check("ignore-crop", VIVE_VIDEO_IGNORE_CROP="1"))
            rows.append(check("reconfigure", frames + [(1, identity), (1, config)] + frames))
            # Marking a comment as frame input returns an error; the following pictures still decode.
            rows.append(check("comment", frames + [(1, comment)] + frames, refusal=True))
    report = {"cases": rows, "frames": sum(r["frames"] for r in rows), "bytes": sum(r["bytes"] for r in rows)}
    (w / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"cases": len(rows), "frames": report["frames"], "bytes": report["bytes"]}))


if __name__ == "__main__":
    main()
