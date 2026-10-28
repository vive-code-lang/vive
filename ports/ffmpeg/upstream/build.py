#!/usr/bin/env python3
"""Build FFmpeg n8.1.1 with the stock or Vive G.711 implementation."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
CACHE = REPO / ".research-cache/ffmpeg"
PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CODECS = "pcm_alaw,pcm_mulaw,pcm_s16le"
FORMATS = CODECS + ",wav"
CONFIG = [
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--disable-ffprobe", "--disable-ffplay", "--enable-ffmpeg",
    "--enable-protocol=file,pipe", "--enable-demuxer=" + FORMATS,
    "--enable-muxer=" + FORMATS + ",crc", "--enable-decoder=" + CODECS,
    "--enable-encoder=" + CODECS, "--enable-filter=aformat,aresample,anull",
]


def prepare(source, archive):
    if source.is_dir():
        return
    # The codeload archive names its top-level directory after the exact Git commit.
    with tarfile.open(archive, "r:gz") as tar:
        prefix = "FFmpeg-" + PIN
        if {p.name.split("/", 1)[0] for p in tar} != {prefix}:
            raise ValueError(f"{archive} must be the FFmpeg codeload archive for {PIN}")
        with tempfile.TemporaryDirectory(dir=source.parent) as tmp:
            tar.extractall(tmp, filter="data")
            (Path(tmp) / prefix).rename(source)


def build(out, archive, library, jobs):
    out.mkdir(parents=True, exist_ok=True)
    mode = "vive" if library else "stock"
    source, target = out / ("src-" + mode), out / mode
    if source.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose a separate --out to build {mode}; this one links a shared reference")
    prepare(source, archive)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if library:
        patch = HERE / "vive-g711.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", str(patch)], cwd=source,
                          env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            subprocess.run(["git", "apply", str(patch)], cwd=source, env=env, check=True)
        # Relink when the supplied external static archive is rebuilt between runs.
        link = out / "link"
        link.mkdir(exist_ok=True)
        staged = link / "libvive_g711.a"
        if library.resolve() != staged:
            shutil.copyfile(library, staged)
        (source / "libavcodec/pcm.c").touch()
    target.mkdir(exist_ok=True)
    flags = [*CONFIG, "--cc=" + os.environ.get("CC", "clang")]
    if library:
        flags.extend(("--enable-version3", "--enable-libvive-g711", "--extra-cflags=-I" + str(HERE),
                      "--extra-ldflags=-L" + str(link)))
    subprocess.run([str(source / "configure"), *flags], check=True, cwd=target, env=env)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], check=True, cwd=target, env=env)
    return target / "ffmpeg"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--out", type=Path, default=CACHE / "vive-substitution")
    p.add_argument("--vive-lib", type=Path,
                   help="Static archive from ports/ffmpeg/build.py. Omit for the stock FFmpeg.")
    p.add_argument("-j", type=int, default=8, help="Parallel make jobs")
    args = p.parse_args()
    print(build(args.out.resolve(), args.archive.resolve(), args.vive_lib, args.j))
