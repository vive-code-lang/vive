"""Compare registered encoder workers, forced keyframes, draining and native reports."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def video(n):
    header = b"YUV4MPEG2 W32 H24 F5:1 Ip A1:1 C420jpeg\n"
    return header + b"".join(b"FRAME\n" + bytes((j * 3 + i * 2 + j // 32) & 255 for j in range(1152))
                             for i in range(n))


def check(stock, candidate):
    common = ["-nostdin", "-y", "-v", "error", "-bitexact", "-i", "input.y4m"]
    raw = ["-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "out.raw"]
    codec = ["-threads", "1", "-c:v", "mpeg4", "-g", "1000", "-sc_threshold", "1000000000",
             "-fflags", "+bitexact", "-flags", "+bitexact"]
    pre = "{fidx}/{sidx} {n} {ni} {pts} {t} {tb} {ptsi} {ti} {tbi}"
    post = pre + " {dts} {dt} {size} {key} {br} {abr}"
    stats = ["-stats_enc_pre", "pre.txt", "-stats_enc_pre_fmt", pre,
             "-stats_enc_post", "post.txt", "-stats_enc_post_fmt", post]
    cases = [
        ("raw", [*common, *raw], ["out.raw"], 0),
        ("recording-time", [*common, "-t", "0.8", *raw], ["out.raw"], 0),
        ("frame-limit", [*common, "-frames:v", "3", *raw], ["out.raw"], 0),
        ("delayed-frames", [*common, *codec, "-bf", "2", *stats, "stream.mkv"], ["stream.mkv", "pre.txt", "post.txt"], 0),
        ("vstats", [*common, *codec, "-vstats_file", "video.txt", "-flags", "+psnr+bitexact", "stream.mkv"], ["stream.mkv", "video.txt"], 0),
        ("loopback", [*common, "-map", "0:v", *codec, "-bf", "2", "stream.mkv", "-dec", "0:0",
                      "-filter_complex", "[dec:0]hflip[out]", "-map", "[out]", *raw], ["stream.mkv", "out.raw"], 0),
        ("open-error", [*common, "-threads", "1", "-c:v", "h263", "bad.mkv"], [], 1),
        ("stats-open-error", [*common, *codec, "-vstats_file", "missing/stats.log", "stream.mkv"], [], 1),
    ]
    for name, mode in [("timestamps", "0,0.6,1.6"), ("expression", "expr:gte(t,n_forced*0.8)"),
                       ("source", "source"), ("scene-metadata", "scd_metadata")]:
        cases.append((name, [*common, *codec, "-force_key_frames", mode, *stats, "stream.mkv"],
                      ["stream.mkv", "post.txt"], 0))
    with tempfile.TemporaryDirectory() as scratch:
        base = Path(scratch)
        folders = [base / "stock", base / "candidate"]
        for folder in folders:
            folder.mkdir()
            (folder / "input.y4m").write_bytes(video(17))
        results = []
        for name, args, outputs, failure in cases:
            observations = []
            for folder, exe in zip(folders, [stock, candidate]):
                for path in outputs:
                    (folder / path).unlink(missing_ok=True)
                run = subprocess.run([exe, *args], cwd=folder, capture_output=True)
                err = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", run.stderr)
                blobs = [(folder / path).read_bytes() for path in outputs] if not failure and not run.returncode else []
                observations.append((run.returncode, err, blobs))
            a, b = observations
            if a != b or bool(a[0]) != bool(failure) or (outputs and not all(a[2])):
                raise ValueError((name, a[0], b[0], a[1], b[1], [len(x) for x in a[2]], [len(x) for x in b[2]]))
            record = dict(case=name, exit_code=b[0], bytes=[len(x) for x in b[2]])
            if "post.txt" in outputs:
                lines = b[2][outputs.index("post.txt")].splitlines()
                record["packets"] = len(lines)
                record["keyframe_packet_positions"] = [i for i, line in enumerate(lines) if b" K " in line]
            results.append(record)
        return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve()), indent=2))
