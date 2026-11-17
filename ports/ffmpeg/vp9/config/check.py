"""Compare VP9 configuration records, MP4 output and optional VideoToolbox decoding."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def client(build, out):
    recipe = ("include ffbuild/config.mak\nprobe:\n\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -Isrc "
              + shlex.quote(str(HERE / "check.c")) + " $(LDFLAGS) libavformat/libavformat.a "
              "libavcodec/libavcodec.a libavutil/libavutil.a $(EXTRALIBS-avformat) $(EXTRALIBS-avcodec) "
              "$(EXTRALIBS-avutil) $(EXTRALIBS) -o " + shlex.quote(str(out)) + "\n")
    subprocess.run(["make", "-sf", "-", "probe"], cwd=build, input=recipe, text=True, check=True)
    return out


def main(stock, vive, samples, work, hardware):
    work.mkdir(parents=True, exist_ok=True)
    clients = [client(b, work / ("check-"+b.name)) for b in (stock, vive)]
    controls = [subprocess.check_output([p]) for p in clients]
    if controls[0] != controls[1]:
        byte = next((i for i, (x, y) in enumerate(zip(*controls)) if x != y), min(map(len, controls)))
        raise ValueError(f"configuration record mismatch at byte {byte}")
    print("Matched 16,384 pixel format, VP9 header, frame rate and configuration record histories.")
    remuxed = 0
    streams = sorted([*samples.glob("*.ivf"), *samples.glob("*.webm")])
    if not streams:
        raise ValueError(f"No VP9 test media in {samples}")
    for src in streams:
        base = ["-hide_banner","-v","error","-nostdin"]
        media = [subprocess.check_output([b/"ffmpeg", *base, "-fflags", "+bitexact", "-i", src, "-map", "0:v:0",
                     "-c:v", "copy", "-map_metadata", "-1", "-movflags", "+frag_keyframe+empty_moov",
                     "-f", "mp4", "pipe:1"]) for b in (stock, vive)]
        if media[0] != media[1]: raise ValueError(f"{src.name}: MP4 output differs")
        remuxed += len(media[0])
    print(f"Matched {len(streams)} MP4 streams, {remuxed} bytes.")
    if hardware:
        probe = HERE.parents[1] / "vt_bitstream/tests/hardware/check.py"
        subprocess.run([sys.executable, probe, "--allow-software", "--report", work / "videotoolbox-results.txt",
                        stock, vive, *streams], check=True)


if __name__ == "__main__":
    args=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","samples","work"): args.add_argument("--"+name,required=True,type=Path)
    args.add_argument("--videotoolbox",action="store_true")
    a=args.parse_args()
    main(a.stock.resolve(),a.vive.resolve(),a.samples.resolve(),a.work.resolve(),a.videotoolbox)
