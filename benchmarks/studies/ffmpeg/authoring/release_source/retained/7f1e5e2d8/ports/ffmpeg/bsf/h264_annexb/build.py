"""Build FFmpeg n8.1.1 with the stock or checked registered h264_mp4toannexb filter."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.build import prepare

GROUPS = {"wire.vive": ("annexb_existing", "annexb_config", "annexb_config_unit", "annexb_plan", "annexb_walk"),
          "filter.vive": ("annexb_install", "annexb_filter", "annexb_close", "annexb_reset")}
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
FLAGS = ["--disable-everything", "--disable-autodetect", "--disable-network", "--disable-doc",
         "--disable-debug", "--disable-ffplay", "--enable-ffprobe", "--enable-ffmpeg",
         "--enable-protocol=file,pipe", "--enable-demuxer=mov,h264,matroska", "--enable-parser=h264",
         "--enable-decoder=h264,wrapped_avframe,pcm_s16le", "--enable-encoder=rawvideo,wrapped_avframe,pcm_s16le",
         "--enable-bsf=h264_mp4toannexb,h264_metadata,extract_extradata", "--enable-muxer=h264,framecrc,framemd5,rawvideo,nut,mov,md5",
         "--enable-filter=scale,format,anull,null"]

def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    for header in ("annexb_vive.h", "h264_annexb_adapter.h"):
        shutil.copyfile(HERE/header, out/header)
    if local_exports:
        from avutil.local_exports import embed_exports
        groups = [(HERE/file, names, True) for file, names in GROUPS.items()]
        embed_exports(out/"h264_annexb_adapter.h", native, core/"runtime",
                      "VIVE_ANNEXB_LOCAL", "annexb_vive.h", groups)
    objects = []
    for file, names in GROUPS.items():
        module = HERE / file
        pairs = [arg for name in names for arg in (name, "vive_" + name)]
        subprocess.run([native, "export-many", module, out, *pairs, "--trust-foreign-module", module], check=True)
        for name in names:
            unit = out / ("vive_" + name + ".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *cflags, "-I", core/"runtime",
                            "-include", HERE/"annexb_vive.h", "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    subprocess.run(["ar", "rcs", out/"libvive_h264_annexb.a", *objects], check=True)

def build(a):
    out, core = a.out.resolve(), a.core.resolve()
    out.mkdir(exist_ok=True, parents=True)
    src, target = out / ("src-" + a.mode), out/a.mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES":str(out)}
    san = SAN if a.sanitize else []
    cflags, ldflags = list(san), list(san)
    flags = [*FLAGS, "--cc=" + a.cc]
    if a.mode == "vive":
        link = out/"link"
        library(link, core, a.native or core/".lake/build/bin/nativeC", a.cc, san, a.local_exports)
        patch = HERE/"ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-version3", "--enable-libvive-h264-annexb"]
        cflags += ["-I" + str(link)]
        ldflags += ["-L" + str(link)]
    if cflags:
        flags.append("--extra-cflags=" + " ".join(cflags))
    if ldflags:
        flags.append("--extra-ldflags=" + " ".join(ldflags))
    subprocess.run([src/"configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make","-j" + str(a.jobs),"ffprobe","ffmpeg"], cwd=target, env=env, check=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--core", type=Path, default=PORT.parents[1]/"core")
    p.add_argument("--native", type=Path)
    p.add_argument("--cc", default="cc")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--local-exports", action="store_true",
                   help="compile checked functions in the registered FFmpeg translation unit")
    p.add_argument("-j", dest="jobs", type=int, default=8)
    build(p.parse_args())
