"""Compare real XEVD frame metadata and every active pixel plane."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def command(exe, flags):
    result = subprocess.run([exe, *flags], capture_output=True)
    log = re.sub(rb" @ 0x[\da-fA-F]+", b"", result.stderr)
    return result.returncode, result.stdout, log


def check_frames(stock, vive, clip, threads, temp):
    runs = []
    for i, build in enumerate((stock, vive)):
        probe = command(build / "ffprobe", ["-v", "error", "-threads", str(threads), "-select_streams", "v:0",
                    "-show_frames", "-show_entries", "frame=pts,pkt_dts,duration,width,height,pix_fmt,key_frame,pict_type",
                    "-of", "json", clip])
        target = temp / f"{i}.yuv"
        decode = command(build / "ffmpeg", ["-v", "error", "-threads", str(threads), "-c:v", "evc",
                    "-i", clip, "-map", "0:v:0", "-fps_mode", "passthrough", "-c:v", "rawvideo",
                    "-threads", "1", "-f", "rawvideo", "-y", target])
        runs.append((probe, decode, target))
    if runs[0][:2] != runs[1][:2]:
        raise ValueError(f"{clip.name}, threads {threads}: ffprobe or ffmpeg results differed: "
                         f"{[(p[0], p[2][:250], d[0], d[2][:250]) for p,d,_ in runs]}")
    if runs[0][0][0] or runs[0][1][0]:
        partial = [target.read_bytes() if target.exists() else b"" for _, _, target in runs]
        if partial[0] != partial[1]:
            raise ValueError(f"{clip.name}: mismatched partial output on refusal")
        return None, runs[0][1][0]
    frames = json.loads(runs[0][0][1])["frames"]
    with runs[0][2].open("rb") as a, runs[1][2].open("rb") as b:
        for i, frame in enumerate(frames):
            if frame["pix_fmt"] != "yuv420p10le":
                raise ValueError(f"unexpected returned format {frame['pix_fmt']}")
            w, h = frame["width"], frame["height"]
            chroma = 2 * ((w + 1) // 2) * ((h + 1) // 2)
            for plane, n in enumerate((2 * w * h, chroma, chroma)):
                left, right = a.read(n), b.read(n)
                if len(left) != n or left != right:
                    raise ValueError(f"{clip.name}: frame {i}, plane {plane} differed")
        if a.read(1) or b.read(1):
            raise ValueError(f"{clip.name}: extra output after {len(frames)} frames")
    return len(frames), 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("clips", nargs="+", type=Path)
    p.add_argument("--threads", type=int, nargs="+", default=[1, 4])
    args = p.parse_args()
    services = []
    for build in (args.stock.resolve(), args.vive.resolve()):
        subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("client.mk").resolve(),
                        "xevd-control"], cwd=build, check=True)
        services.append(subprocess.check_output([build / "xevd-control"]))
    if services[0] != services[1]:
        raise ValueError("callback traces, retained packets or strided plane contents differ")
    histories = len(re.findall(rb"case \d+/\d+ opened", services[0]))
    receives = len(re.findall(rb"step \d+ rc", services[0]))
    print(f"{histories} SDK histories, {receives} receive calls matched", flush=True)
    observations = 0
    with tempfile.TemporaryDirectory(prefix="xevd-planes-") as out:
        for clip in args.clips:
            for threads in args.threads:
                n, code = check_frames(args.stock, args.vive, clip.resolve(), threads, Path(out))
                if n is None:
                    outcome = f"stock and candidate both terminated by signal {-code}" if code < 0 else f"matching refusal, ffmpeg exit {code}"
                    print(f"{clip.name}, {threads} decoder threads: {outcome}", flush=True)
                    continue
                observations += n
                print(f"{clip.name}, {threads} decoder threads: {n} frames", flush=True)
    print(f"{observations} frames, {3 * observations} exact plane comparisons")


if __name__ == "__main__":
    main()
