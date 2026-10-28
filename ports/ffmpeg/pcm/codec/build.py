"""Build FFmpeg 8.1.1 with the registered PCM codec callbacks."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
sys.path.insert(0, str(HERE.parents[1]))
from upstream.build import prepare
from pcm.build import PACKED, PLANAR

NAMES = ("pcm_codec_kind", "pcm_codec_init", "pcm_codec_bytes", "pcm_codec_frame")
CODECS = tuple("pcm_" + name for name in (*PACKED, *PLANAR))
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]


def library(link, native, runtime, cc, flags=(), source=HERE / "codec.vive"):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("pcm_codec_vive.h", "pcm_codec_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    objs = []
    for entry in NAMES:
        generated = link / (entry + ".c")
        obj = generated.with_suffix(".o")
        with generated.open("w") as out:
            subprocess.run([native, "export", source, entry, "vive_" + entry,
                            "--trust-foreign-module", source], stdout=out, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *flags, "-I", runtime,
                        "-c", generated, "-o", obj], check=True)
        objs.append(obj)
    archive = link / "libvive_pcm_codec.a"
    subprocess.run(["ar", "rcs", archive, *objs], check=True)
    return archive


def build(a):
    root = a.out.resolve()
    root.mkdir(parents=True, exist_ok=True)
    src, dest = root / ("src-" + a.mode), root / a.mode
    prepare(src, a.archive.resolve())
    dest.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(root))
    san = SAN if a.sanitize else []
    cflags, ldflags = list(san), list(san)
    formats = "wav,nut,mov,voc,au,pcm_s16le,pcm_s16be,pcm_u8"
    configure = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
                 "--disable-network", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
                 "--enable-protocol=file,pipe,md5", "--enable-filter=aresample,aformat,anull",
                 "--enable-muxer=" + formats + ",framecrc,crc,null", "--enable-demuxer=" + formats,
                 "--enable-encoder=" + ",".join((*CODECS, "rawvideo")), "--enable-decoder=" + ",".join(CODECS),
                 "--cc=" + a.cc]
    if a.mode == "vive":
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        link = root / "link"
        library(link, a.native.resolve(), a.runtime.resolve(), a.cc, san)
        cflags += ["-I" + str(link)]
        ldflags += ["-L" + str(link)]
        configure += ["--enable-libvive-pcm-codec"]
    if cflags:
        configure += ["--extra-cflags=" + " ".join(cflags), "--extra-ldflags=" + " ".join(ldflags)]
    if not (dest / "config.h").exists():
        subprocess.run([src / "configure", *configure], cwd=dest, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), "ffmpeg", "ffprobe"], cwd=dest, env=env, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=2)
    build(p.parse_args())
