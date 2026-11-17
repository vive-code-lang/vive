"""Build isolated stock and checked FLAC encoders from the pinned FFmpeg release."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare
from flac_build import CODECS, FORMATS

sys.path.insert(0, str(HERE.parent))
from native_exports import export_sources

OUT = CACHE / "flac-wide-encoder-callback"
CHANNEL_ROOTS = ("flac_enc_unpack", "flac_enc_stereo", "flac_enc_wasted")
SETTINGS_ROOTS = tuple("flac_enc_" + part for part in
                       ("depth", "layout", "rate", "profile", "block", "frame_limit", "streaminfo"))
FRAME_ROOTS = ("flac_enc_planes", "flac_enc_measure", "flac_enc_serialize", "flac_enc_packet", "flac_enc_digest")
MODULES = (("channels", CHANNEL_ROOTS), ("settings", SETTINGS_ROOTS), ("frame", FRAME_ROOTS),
           ("write", ("flac_write_subframe",)), ("model", ("flac_subframe_model",)))
REGISTERED_ROOTS = tuple(name for _, roots in MODULES for name in roots)


def library(link, native, cc, vive_root, external):
    include = link / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("flac_encode_vive.h", "flac_encode_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    settings = vive_root / "ports/ffmpeg/flac/encode"
    lpc = vive_root / "ports/ffmpeg/lpc"
    for header in ("settings.h", "settings_adapter.h"):
        shutil.copyfile(settings / header, include / ("flac_enc_" + header))
    shutil.copyfile(settings / "frame_bridge.h", include / "frame_bridge.h")
    for header in ("lpc_arithmetic.h", "lpc_rounding.h"):
        shutil.copyfile(lpc / header, include / header)
    archive = link / "libvive_flac_encode.a"
    if external:
        shutil.copyfile(external, archive)
        return
    objects = []
    for module, names in MODULES:
        source = settings / (module + ".vive")
        grants = ()
        arithmetic_flags = ()
        if module == "frame":
            grants = ("--trust-foreign-module", source)
        elif module == "model":
            grants = ("--trust-foreign-module", lpc / "lpc_math.vive",
                      "--trust-asm-module", lpc / "lpc_rvv.vive")
            # FFmpeg evaluates LPC's native floating expressions with these
            # options. They affect the exception flags seen by AVCodec callers.
            arithmetic_flags = ("-fno-math-errno", "-fno-signed-zeros")
        for unit in export_sources(native, link, [(source, names)], grants=grants):
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *arithmetic_flags, "-I", vive_root / "core/runtime",
                            "-include", include / "flac_encode_vive.h", "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    with tempfile.TemporaryDirectory(dir=link) as temp:
        fresh = Path(temp) / archive.name
        subprocess.run(["ar", "rcs", fresh, *objects], check=True)
        fresh.replace(archive)


def build(out, archive, mode, native, cc, jobs, vive_root, external):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose an independent output directory for {mode}")
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", f"--cc={cc}",
             "--enable-protocol=file,pipe", f"--enable-demuxer={FORMATS}", f"--enable-muxer={FORMATS}",
             f"--enable-decoder={CODECS}", f"--enable-encoder={CODECS}", "--enable-parser=flac",
             "--enable-filter=aformat,aresample,anull"]
    if mode == "vive":
        link = out / "link"
        library(link, native, cc, vive_root, external)
        patch = HERE / "flac_encode.patch"

        def applies(*flags):
            return subprocess.run(["git", "apply", "--check", *flags, patch], cwd=src,
                                  env=env, capture_output=True).returncode == 0

        if not applies("--reverse"):
            if not applies():
                stock_source = out / "src-stock"
                prepare(stock_source, archive)
                for relative in ("configure", "libavcodec/flacenc.c"):
                    shutil.copyfile(stock_source / relative, src / relative)
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavcodec/flacenc.c").touch()
        flags += ["--enable-version3", "--enable-libvive-flac-encode",
                  f"--extra-cflags=-I{link / 'include'}", f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--vive-root", type=Path, default=REPO)
    p.add_argument("--library", type=Path, help="link a separately supplied archive instead of generating one")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=6)
    args = p.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode, args.native_c.resolve(),
                    args.cc, args.j, args.vive_root.resolve(), args.library))
