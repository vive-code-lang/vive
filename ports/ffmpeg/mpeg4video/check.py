"""Compare registered MPEG-4 Part 2 streams, encodings, parser and reference state."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def qualify(build, samples, out):
    out.mkdir(parents=True, exist_ok=True)
    original = ["demo.m4v", "mpeg4_sstp_dpcm.m4v", "packed_bframes.avi", "xvid_vlc_trac7411.h263",
                "reserved-color-tags.m4v", "resize_up-down.h263", "resize_down-up.h263"]
    clip = (samples / "demo.m4v").read_bytes()
    for name, payload in {"cut": clip[:43], "partial": clip[:4095], "broken": clip[:53] + bytes(85) + clip[138:4095]}.items():
        (out / (name + ".m4v")).write_bytes(payload)
    frames = b"".join(bytes(((x * (f + 3) + y * 5) ^ (x * y >> 1) ^ (f * 11)) & 255
                            for y in range(h) for x in range(w))
                      for f in range(29) for w, h in ((80, 64), (40, 32), (40, 32)))
    raw = out / "source.yuv"
    raw.write_bytes(frames)
    profiles = {"simple": ["-bf", "0"], "bframes": ["-bf", "2", "-g", "7"],
                "qpel": ["-bf", "2", "-flags", "+qpel+bitexact"], "partitions": ["-data_partitioning", "1"],
                "fields": ["-flags", "+ildct+ilme+bitexact", "-top", "1"],
                "matrix": ["-mpeg_quant", "1", "-alternate_scan", "1"]}
    summary = {}
    for arm in ("stock", "vive"):
        target = build / arm
        dest = out / arm
        dest.mkdir(exist_ok=True)
        ff = [target / "ffmpeg", "-v", "error", "-nostdin", "-bitexact"]
        current = {}

        def compare(name, cmd, valid=False):
            run = subprocess.run(cmd, capture_output=True)
            current[name] = [run.returncode, len(run.stdout)]
            if valid and (run.returncode or not run.stdout):
                raise RuntimeError(f"{name} failed on {arm}: {run.stderr.decode(errors='replace')}")
            path = dest / name
            path.write_bytes(run.stdout)
            (dest / (name + ".log")).write_bytes(run.stderr)
            if arm == "vive" and (current[name] != summary["stock"][name] or run.stdout != (out / "stock" / name).read_bytes()):
                raise ValueError(f"{name}: registered output differs")
            return path

        client = client_link(target)
        client[client.index("ffprobe_g")] = str(dest / "state")
        client[1:1] = ["-O2", "-DHAVE_AV_CONFIG_H", "-I", target, "-I", target / "src", HERE / "state.c"]
        subprocess.run(client, cwd=target, check=True)
        compare("state.bin", [dest / "state", samples / "demo.m4v"], valid=True)

        def decode(p, key, valid=False):
            compare(key, [*ff, "-threads", "1", "-c:v", "mpeg4", "-i", p, "-map", "0:v:0",
                          "-fps_mode", "passthrough", "-c:v", "rawvideo", "-threads:v", "1",
                          "-f", "framecrc", "-"], valid=valid)
        for name in original:
            decode(samples / name, name + ".frames", valid=name in original[:4])
        for name in ("cut", "partial", "broken"):
            decode(out / (name + ".m4v"), name + ".frames")
        for name, flags in profiles.items():
            bitstream = compare(name + ".m4v", [*ff, "-pixel_format", "yuv420p", "-video_size", "80x64",
                "-framerate", "25", "-f", "rawvideo", "-i", raw, "-c:v", "mpeg4", "-threads:v", "1",
                "-q:v", "4", *flags, "-f", "m4v", "-"], valid=True)
            decode(bitstream, name + ".frames", valid=True)
        summary[arm] = current
    (out / "results.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary["vive"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", required=True, type=Path)
    p.add_argument("--samples", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    print(qualify(args.build.resolve(), args.samples.resolve(), args.out.resolve()))
