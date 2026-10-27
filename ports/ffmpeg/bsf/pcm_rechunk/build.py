"""Build the original FFmpeg tools with the stock or checked PCM rechunk filter."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.local_exports import embed_exports
from upstream.build import prepare

EXPORTS = {"policy.vive": ("rechunk_setup", "rechunk_clock", "rechunk_advance"),
           "filter.vive": ("rechunk_filter",)}
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]

def library(link, core, cc, native=None, flags=(), source=HERE, local_exports=False):
    link.mkdir(parents=True, exist_ok=True)
    compiler = native or core / ".lake/build/bin/nativeC"
    for name in ("rechunk_vive.h", "pcm_rechunk_vive_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    objects = []
    groups = []
    for module, names in EXPORTS.items():
        path = source / module
        groups.append((path, names, module == "filter.vive"))
        pairs = [arg for name in names for arg in (name, "vive_" + name)]
        trust = ["--trust-foreign-module", path] if module == "filter.vive" else []
        subprocess.run([compiler, "export-many", path, link,
                        *pairs, *trust], check=True)
        for name in names:
            unit = link / ("vive_" + name + ".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *flags, "-I", core / "runtime",
                            "-include", HERE / "rechunk_vive.h", "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    archive = link / "libvive_pcm_rechunk.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    if local_exports:
        embed_exports(link / "pcm_rechunk_vive_adapter.h", compiler, core / "runtime",
                      "VIVE_PCM_RECHUNK_ROOTS", "rechunk_vive.h", groups)
    return archive

def build(args):
    out, core = args.out.resolve(), args.core.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + args.mode), out / args.mode
    prepare(src, args.archive.resolve())
    target.mkdir(exist_ok=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    san = SAN if args.sanitize else []
    cflags, ldflags = list(san), list(san)
    flags = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc",
             "--disable-debug", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
             "--enable-protocol=file,pipe", "--enable-bsf=pcm_rechunk", "--enable-parser=mpegvideo",
             "--enable-demuxer=daud,wav,pcm_s16le,mpegps,mxf,gxf",
             "--enable-muxer=daud,wav,pcm_s16le,framecrc,framemd5,md5,mpeg2vob,mxf,mxf_d10,mxf_opatom,gxf",
             "--enable-encoder=pcm_s24daud,pcm_s16le,pcm_dvd,rawvideo",
             "--enable-decoder=pcm_s24daud,pcm_s16le,pcm_dvd,mpeg2video,pcm_s24le",
             "--enable-filter=aresample,anull,aformat", "--cc=" + args.cc]
    if args.mode == "vive":
        link = out / "link"
        library(link, core, args.cc, args.native, san, local_exports=args.local_exports)
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-version3", "--enable-libvive-pcm-rechunk"]
        cflags += ["-I" + str(link)]
        ldflags += ["-L" + str(link)]
    if cflags:
        flags.append("--extra-cflags=" + " ".join(cflags))
    if ldflags:
        flags.append("--extra-ldflags=" + " ".join(ldflags))
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    p.add_argument("--native", type=Path)
    p.add_argument("--cc", default="cc")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--external-exports", dest="local_exports", action="store_false",
                   help="call checked archive roots instead of embedding them in pcm_rechunk.c")
    p.add_argument("-j", dest="jobs", type=int, default=4)
    build(p.parse_args())
