"""Compare registered VP5/VP6 decoding, frame lifetimes and recovery after packet or allocation failure."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.video_decoder_check import Tape, client, compare

SAMPLES = (
    "vp5/potter512-400-partial.avi", "vp6/interlaced32x32.avi", "vp6/interlaced32x64.avi",
    "ea-vp6/g36.vp6", "ea-vp6/MovieSkirmishGondor.vp6", "ea-vp6/SmallRing.vp6",
    "ea-vp6/THX_logo.vp6", "flash-vp6/300x180-Scr-f8-056alpha.mov",
    "flash-vp6/300x180-Scr-f8-056alpha.flv", "flash-vp6/clip1024.flv",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--repaired", type=Path,
                        help="native FFmpeg with the archived four VP56 recovery fixes")
    a = parser.parse_args()
    w = a.work.resolve()
    w.mkdir(exist_ok=True, parents=True)
    stock, checked = (client(path.resolve(), w / name)
                      for name, path in (("stock", a.stock), ("checked", a.vive)))
    ordinary = (stock, checked)
    rows, tapes = [], {}
    for sample in SAMPLES:
        name = sample.replace("/", "-")
        path = w / (name + ".tape")
        subprocess.run([stock, "dump", a.samples / sample, path], check=True, capture_output=True)
        tape = Tape.read(path)
        tapes[sample] = tape
        rows.append(compare(name, ordinary, path, w, count=len(tape.packets)))
        if sample in (SAMPLES[0], SAMPLES[-1]):
            for drop in (-16, 32, 48):
                rows.append(compare(name + "-loopfilter-" + str(drop), ordinary, path, w,
                                    count=len(tape.packets), VIVE_VIDEO_FILTER=str(drop)))
        if sample.endswith("056alpha.mov"):
            rows.append(compare(name + "-skip-alpha", ordinary, path, w,
                                count=len(tape.packets), skip=1))
    if a.repaired:
        recovery = (client(a.repaired.resolve(), w / "repaired"), checked)
        small, large, alpha = [tapes[SAMPLES[i]] for i in (1, 2, 7)]
        def changed(name, tape, packets, **opts):
            path = tape.write(w / (name + ".tape"), packets)
            rows.append(compare(name, recovery, path, w, count=len(packets), **opts))

        # Each valid keyframe reconstructs the references on the same live context.
        small_frames, large_frames = small.packets[:3], large.packets[:3]
        changed("resize", small, small_frames + large_frames + small_frames)
        changed("flush-keyframe", small, small_frames * 2, flush=len(small_frames))
        changed("refused-frame-retry", small, small_frames * 2, fault=2, refusal=True)
        changed("resize-over-pixel-budget", small, small_frames + large_frames + small_frames,
                max_pixels=32 * 32, refusal=True)

        key, payload = alpha.packets[0]
        end = 3 + int.from_bytes(payload[:3], "big")
        good = alpha.packets[:4]
        bad = {
            "truncated-envelope": payload[:2],
            "oversize-primary": b"\xff\xff\xff" + payload[3:],
            "short-primary": b"\x00\x00\x01" + payload[3:],
            "missing-alpha": payload[:end],
            "short-alpha": payload[:end + 1],
        }
        for name, packet in bad.items():
            changed(name + "-recover", alpha, [good[0], (key, packet)] + good, refusal=True)
        inter = next(packet for packet in alpha.packets if not packet[0] & 1)
        changed("inter-without-reference", alpha, [inter] + good, refusal=True)
    report = {"registered": ["vp5", "vp6", "vp6a", "vp6f"], "cases": rows}
    (w / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"cases": len(rows), "frames": sum(row["frames"] for row in rows),
                      "bytes": sum(row["bytes"] for row in rows),
                      "errors": sum(row["errors"] for row in rows)}))


if __name__ == "__main__":
    main()
