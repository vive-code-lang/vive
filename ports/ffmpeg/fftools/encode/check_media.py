"""Compare audio, subtitle and scene-key encoding on a full FFmpeg configuration."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import video


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp)
        dirs = [base / "stock", base / "candidate"]
        pcm = b"".join(struct.pack("<hh", ((i * 7919) & 65535) - 32768, ((i * 1103) & 65535) - 32768)
                       for i in range(4753))
        for d in dirs:
            d.mkdir()
            (d / "audio.raw").write_bytes(pcm)
            (d / "video.y4m").write_bytes(video(17))
            (d / "input.srt").write_text("1\n00:00:00,300 --> 00:00:01,200\nFirst line\n\n"
                                         "2\n00:00:01,600 --> 00:00:03,500\nSecond line\n")
        audio = ["-f", "s16le", "-ar", "48000", "-ac", "2", "-i", "audio.raw"]
        stats = ["-stats_enc_pre", "frames.txt", "-stats_enc_pre_fmt", "{n} {sn} {samp} {pts} {t}",
                 "-stats_enc_post", "packets.txt", "-stats_enc_post_fmt", "{n} {pts} {dts} {key} {size} {br} {abr}"]
        jobs = [
            ("pcm-stereo", [*audio, "-c:a", "pcm_s16le", *stats, "-f", "s16le", "audio.out"], ["audio.out", "frames.txt", "packets.txt"]),
            ("fixed-aac", [*audio, "-c:a", "aac", "-flags", "+bitexact", *stats, "-f", "adts", "audio.out"], ["audio.out", "frames.txt", "packets.txt"]),
            ("subtitle-ass", ["-f", "srt", "-i", "input.srt", "-c:s", "ass", "-f", "ass", "sub.ass"], ["sub.ass"]),
            ("subtitle-seek", ["-f", "srt", "-i", "input.srt", "-ss", "1", "-t", "2", "-c:s", "ass", "-f", "ass", "sub.ass"], ["sub.ass"]),
            ("scene-key", ["-i", "video.y4m", "-vf", "metadata=mode=add:key=lavfi.scd.time:value=1:enable='eq(n,3)+eq(n,9)'",
                           "-c:v", "mpeg4", "-g", "1000", "-sc_threshold", "1000000000", "-threads", "1",
                           "-force_key_frames", "scd_metadata", "-flags", "+bitexact", "-fflags", "+bitexact",
                           "-stats_enc_post", "keys.txt", "-stats_enc_post_fmt", "{n} {key}", "scene.mkv"], ["scene.mkv", "keys.txt"]),
        ]
        out = []
        for name, args, files in jobs:
            output = []
            for exe, d in zip([stock, candidate], dirs):
                p = subprocess.run([exe, "-nostdin", "-v", "error", "-y", "-bitexact", *args], cwd=d, capture_output=True)
                if p.returncode:
                    raise RuntimeError((name, exe, p.returncode, p.stderr))
                output.append([(d / f).read_bytes() for f in files])
            if output[0] != output[1] or not all(output[0]):
                raise ValueError((name, [len(b) for b in output[0]], [len(b) for b in output[1]]))
            row = {"case": name, "exit_code": 0, "bytes": [len(b) for b in output[1]]}
            if name == "pcm-stereo" and output[1][0] != pcm:
                raise ValueError("PCM samples changed")
            if name in ("pcm-stereo", "fixed-aac"):
                rows = [line.split() for line in output[1][1].splitlines()]
                row["samples_per_frame"] = [int(line[2]) for line in rows]
                assert sum(row["samples_per_frame"]) == 4753, row
            if name == "scene-key":
                forced = [int(n) for n, state in (line.split() for line in output[1][1].splitlines()) if state == b"K"]
                assert forced == [0, 3, 9], forced
                row["keyframes"] = forced
            out.append(row)
        return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve()), indent=2))
