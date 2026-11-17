"""Register each checked ADPCM packet decoder directly in FFmpeg's codec table."""
from importlib import import_module
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ADPCM = HERE.parent
sys.path.insert(0, str(ADPCM.parent))
from avutil.local_exports import archive_exports
from adpcm import build as yamaha
from adpcm.encoders import provider as encoders
from bsf.annexb_build import COMMON
from upstream.build import prepare

GROUPS = ("console", "ea", "game", "ima_blocks", "ima_game", "sanyo", "voice")
PROVIDERS = {group: import_module("adpcm." + group + ".provider") for group in GROUPS}
DECODERS = {codec: callback for group in PROVIDERS.values() for codec, callback in group.DECODERS.items()}
DECODE_ROOTS = {}
for group, provider in PROVIDERS.items():
    for source, roots in provider.ROOTS.items():
        path = Path(source)
        if path.parts[0] != group:
            path = Path(group) / path
        DECODE_ROOTS[ADPCM / path] = roots
DECODE_ROOTS[HERE / "lifecycle.vive"] = ("adpcm_admit", "adpcm_seed")
ENCODE_ROOTS = {ADPCM / source: names for source, names in encoders.ROOTS.items()}
ROOTS = DECODE_ROOTS | ENCODE_ROOTS

FLAGS = [
    "--enable-decoder=" + ",".join(codec.lower() for codec in DECODERS),
    "--enable-encoder=" + ",".join(codec.lower() for codec in encoders.ENCODERS),
    "--enable-demuxer=adp,alp,apc,apm,argo_asf,argo_brp,argo_cvg,ast,aiff,avi,dxa,ea,ea_cdata,"
    "ea_1s,flv,fourxm,genh,iss,kvag,mov,pp_bnk,psxstr,rsd,smjpeg,smush,str,swf,thp,voc,wsaud,wsvqa,xa",
    "--enable-muxer=alp,apm,argo_asf,aiff,crc,flv,framecrc,framemd5,kvag,mov,pcm_s16le,swf,wsaud",
    "--enable-filter=aresample,aformat",
]


def library(out, core, native, cc, cflags=()):
    out.mkdir(parents=True, exist_ok=True)
    includes = []
    callbacks = []
    for group in (*GROUPS, "family", "encoders"):
        headers = out / "adpcm" / group
        headers.mkdir(parents=True, exist_ok=True)
        for source in (ADPCM / group).glob("*.h"):
            shutil.copyfile(source, headers / source.name)
        includes.append(f'#include <adpcm/{group}/api.h>')
        if group in PROVIDERS:
            callbacks.append(f'#include <adpcm/{group}/decode.h>')
    callbacks.append("#include <adpcm/family/lifecycle.h>")
    api = "adpcm_family_api.h"
    (out / api).write_text("#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n"
                           "#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY\n" + "\n".join(includes) + "\n#endif\n")
    adapters = out / "adpcm_family_callbacks.h"
    chain = [f'((id) == AV_CODEC_ID_{codec} ? {callback} :' for codec, callback in DECODERS.items()]
    chain.append("ADPCM_FRAME(id)" + ")" * len(DECODERS))
    adapters.write_text("#include <adpcm_family_api.h>\n" + "\n".join(callbacks)
                        + "\n#define VIVE_ADPCM_FAMILY_FRAME(id) " + " \\\n    ".join(chain) + "\n")
    groups = [(source, names, ()) for source, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, api, "libvive_adpcm_family.a",
                           groups, [*cflags, "-I", out])


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    stock = out / "src-stock"
    prepare(stock, args.archive.resolve())
    src = out / ("src-" + args.mode)
    target = out / args.mode
    target.mkdir(exist_ok=True)
    flags = [*COMMON, *yamaha.FLAGS, *FLAGS, *args.extra, "--cc=" + args.cc]
    if args.gpl:
        flags.append("--enable-gpl")
    if args.mode == "vive":
        prepare(src, args.archive.resolve())
        for name in ("configure", "libavcodec/adpcm.c", "libavcodec/adpcmenc.c"):
            shutil.copyfile(stock / name, src / name)
        for patch in (ADPCM / "ffmpeg.patch", HERE / "ffmpeg.patch", HERE / "registration.patch",
                      ADPCM / "encoders/registration.patch", HERE / "lifecycle.patch"):
            subprocess.run(["git", "apply", patch], cwd=src, check=True)
        link = out / "link"
        core = args.core.resolve()
        native = core / ".lake/build/bin/nativeC"
        yamaha.library(link, core, native, args.cc)
        library(link, core, native, args.cc)
        flags.extend(["--enable-libvive-adpcm", "--enable-libvive-adpcm-family",
                      "--extra-cflags=-I" + str(link), "--extra-ldflags=-L" + str(link)])
    subprocess.run([src / "configure", *flags], cwd=target, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=target, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--core", type=Path, default=ADPCM.parents[2] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--gpl", action="store_true", help="enable FFmpeg's GPL-configured game codecs")
    p.add_argument("--extra", action="append", default=[], help="additional FFmpeg configure option")
    p.add_argument("-j", dest="jobs", type=int, default=os.cpu_count())
    build(p.parse_args())
