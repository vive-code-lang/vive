"""Build the registered Apple Lossless encoder with checked packet policy and LPC analysis."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from pcm.codec.build import SAN
from upstream.build import prepare

ROOTS = {
    "frames": ("alac_encoder_init", "alac_encoder_close", "alac_encoder_send"),
    "groups": ("alac_encode_groups",),
    "header": ("alac_encode_cookie", "alac_element_header", "alac_end_packet", "alac_stereo_header"),
    "samples": ("alac_verbatim_samples", "alac_prepare_samples", "alac_write_low", "alac_stereo_mode"),
    "predict": ("alac_fixed_coefficients", "alac_write_coefficients", "alac_encode_predict"),
    "entropy": ("alac_encode_residuals",),
    "model": ("alac_choose_model",),
}


def library(out, native, cc, runtime):
    from native_exports import export_sources
    out.mkdir(parents=True, exist_ok=True)
    shared = PORT / "lpc"
    for header in ("lpc_arithmetic.h", "lpc_rounding.h"):
        shutil.copyfile(shared / header, out / header)
    for header in ("alac_encoder_registered.h", "alac_encoder_exports.h"):
        shutil.copyfile(HERE / header, out / header)
    objects = []
    for module, names in ROOTS.items():
        source = HERE / (module + ".vive")
        grants = []
        if module in ("groups", "frames"):
            grants = ["--trust-foreign-module", source]
        elif module == "model":
            grants = ["--trust-foreign-module", shared / "lpc_math.vive",
                      "--trust-asm-module", shared / "lpc_rvv.vive"]
        for unit in export_sources(native, out, [(source, names)], grants=grants):
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-include",
                            HERE / "alac_encoder_exports.h", "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    archive = out / "libvive_alac_encode.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


COMPONENTS = (
    "--enable-protocol=file,pipe,md5",
    "--enable-demuxer=wav,mov,caf,matroska,pcm_s16le,pcm_s24le,pcm_s32le,data",
    "--enable-muxer=wav,mov,mp4,ipod,caf,matroska,pcm_s16le,pcm_s16be,pcm_s24le,pcm_s32le,framecrc,crc,md5,data,null",
    "--enable-decoder=alac,pcm_s16le,pcm_s24le,pcm_s32le",
    "--enable-encoder=alac,pcm_s16le,pcm_s16be,pcm_s24le,pcm_s32le",
    "--enable-filter=aresample,aformat,anull",
)


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source, target = out / ("src-" + args.mode), out / args.mode
    target.mkdir(exist_ok=True)
    prepare(source, args.archive.resolve())
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-network", "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe",
             "--enable-version3", "--cc=" + args.cc, *COMPONENTS]
    if args.encoder_only:
        flags += ["--disable-decoder=alac", "--disable-muxer=mov,mp4,ipod,caf,matroska"]
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    cflags = list(SAN) if args.sanitize else []
    ldflags = cflags.copy()
    make = ["make", f"-j{args.jobs}"]
    if args.mode == "vive":
        patch = HERE / "registered.patch"
        applied = subprocess.run(["git", "apply", "--reverse", "--check", patch],
                                 cwd=source, env=env, capture_output=True)
        if applied.returncode:
            subprocess.run(["git", "apply", patch], cwd=source, env=env, check=True)
        link = out / "link"
        link.mkdir(exist_ok=True)
        cc = args.cc
        if args.sanitize:
            wrapper = link / "cc-instrumented"
            wrapper.write_text("#!/bin/sh\nexec " + shlex.join([cc, *SAN]) + ' "$@"\n')
            wrapper.chmod(0o755)
            cc = str(wrapper)
        core = args.core.resolve()
        archive = library(link, core / ".lake/build/bin/nativeC", cc, core / "runtime")
        dependencies = out / "alac-link.mk"
        dependencies.write_text(f"include Makefile\nffmpeg_g ffprobe_g: {archive}\n")
        make += ["-f", str(dependencies)]
        flags.append("--enable-libvive-alac-encode")
        cflags.append("-I" + str(link))
        ldflags.append("-L" + str(link))
        if args.hooks:
            cflags.append("-DVIVE_ALAC_ENC_TESTS")
    if cflags:
        flags += ["--extra-cflags=" + " ".join(cflags), "--extra-ldflags=" + " ".join(ldflags)]
    subprocess.run([source / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run([*make, "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("stock", "vive"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=CORE)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--hooks", action="store_true")
    parser.add_argument("--encoder-only", action="store_true")
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count())
    build(parser.parse_args())
