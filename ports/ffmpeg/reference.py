"""Build the unmodified FFmpeg reference used by the Vive port."""

import argparse
import os
from pathlib import Path
import subprocess


REVISION = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
RELEASE = "8.1.1"
ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / ".research-cache/ffmpeg"
PCM = "pcm_s16le,pcm_s24be,pcm_s32le,pcm_mulaw,pcm_alaw"


def configure_args():
    return [
        "--disable-everything", "--disable-autodetect", "--disable-doc",
        "--disable-debug", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
        "--enable-protocol=file,pipe", f"--enable-demuxer={PCM},wav,flac,image2,image2pipe,rawvideo,yuv4mpegpipe",
        f"--enable-muxer={PCM},wav,flac,image2,image2pipe,rawvideo,yuv4mpegpipe,crc,framecrc,framemd5",
        f"--enable-decoder={PCM},flac,adpcm_ima_wav,qoi,rawvideo,pgmyuv",
        f"--enable-encoder={PCM},flac,adpcm_ima_wav,qoi,rawvideo,wrapped_avframe",
        "--enable-parser=qoi,flac",
        "--enable-filter=aformat,aresample,format,scale,anull,null,volume",
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--build", type=Path, help="use a separate build directory under the same source pin")
    parser.add_argument("-j", type=int, default=min(8, os.cpu_count() or 1))
    args = parser.parse_args()
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    source = cache / f"FFmpeg-{REVISION}"
    if not source.exists():
        archive = cache / f"n{RELEASE}.tar.gz"
        subprocess.run(["curl", "-fLsS", f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{REVISION}",
                        "-o", str(archive)], check=True)
        subprocess.run(["tar", "-xzf", archive, "-C", cache], check=True)
    if (source / "RELEASE").read_text().strip() != RELEASE:
        raise SystemExit(f"expected upstream FFmpeg {RELEASE} at {source}")
    build = args.build.resolve() if args.build else cache / "build"
    build.mkdir(parents=True, exist_ok=True)
    # FFmpeg's version.sh consults the nearest Git checkout when VERSION is absent.
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(cache))
    subprocess.run([source / "configure", *configure_args(), "--cc=" + os.environ.get("CC", "clang")], cwd=build, env=env, check=True)
    subprocess.run(["make", f"-j{args.j}", "ffmpeg", "ffprobe"], cwd=build, env=env, check=True)
    version = subprocess.check_output([build / "ffmpeg", "-version"], text=True).splitlines()[0]
    if not version.startswith(f"ffmpeg version {RELEASE} "):
        raise SystemExit(f"unexpected reference banner: {version}")
    print(build / "ffmpeg")


if __name__ == "__main__":
    main()
