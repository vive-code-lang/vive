"""Build FFmpeg 8.1.1 with registered still-image pipe packet and probe policies."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from upstream.build import prepare

FORMAT_PROBES = (
    "cri exr jpegxs pictor pgx sunrast hdr xpm vbn dds j2k tiff gif qoi sgi dpx "
    "photocd xbm pcx psd qdraw gem svg xwd webp"
).split()
PIPES = "png jpeg jpegls bmp pbm pgm pgmyuv ppm pam pfm phm".split() + FORMAT_PROBES
CODECS = "rawvideo,png,mjpeg,jpegls,bmp,pbm,pgm,pgmyuv,ppm,pam,pfm,phm"
DECODERS = CODECS + ",cri,dds,dpx,exr,gem,gif,hdr,jpeg2000,pcx,pgx,photocd,pictor,psd,qdraw,qoi,sgi,sunrast,tiff,vbn,xbm,xpm,xwd,webp"
MODULES = {"header": ("imagepipe_clock", "imagepipe_stream", "imagepipe_initial"),
           "packet": ("imagepipe_read",),
           "formats": tuple("imagepipe_" + name for name in FORMAT_PROBES),
           "probe": ("imagepipe_png", "imagepipe_bmp", "imagepipe_pnm", "imagepipe_gray", "imagepipe_jpeg", "imagepipe_jpegls")}
FLAGS = ["--disable-everything", "--disable-autodetect", "--disable-debug", "--disable-doc",
         "--disable-network", "--disable-ffplay", "--enable-zlib", "--enable-ffmpeg", "--enable-ffprobe",
         "--enable-protocol=file,pipe", "--enable-demuxer=image2,image2pipe,image_jpegxl_pipe,rawvideo," +
         ",".join("image_" + name + "_pipe" for name in PIPES),
         "--enable-muxer=image2,image2pipe,rawvideo,framecrc,framemd5,null", "--enable-encoder=" + CODECS + ",hdr,pcx,qoi,vbn,xwd,pcm_s16le",
         "--enable-decoder=" + DECODERS, "--enable-parser=png,mjpeg,bmp,pnm,gif,jpeg2000,jpegxl,webp", "--enable-filter=scale,format,null"]


def library(link, core, cc, native=None, sources=None, flags=()):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for module, entries in MODULES.items():
        src = (sources or {}).get(module, HERE / (module + ".vive"))
        if module == "packet":
            entries += ("imagepipe_size", "imagepipe_finish")
        trust = ["--trust-foreign-module", src] if module == "packet" else []
        for entry in entries:
            c, obj = link / (entry + ".c"), link / (entry + ".o")
            with c.open("w") as out:
                subprocess.run([native or core / ".lake/build/bin/nativeC", "export", src, entry,
                                "vive_" + entry, *trust], cwd=core, stdout=out, check=True)
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", *flags, "-I", core / "runtime", "-include",
                            HERE / "vive_imagepipe.h", "-c", c, "-o", obj], check=True)
            objects.append(obj)
    archive = link / "libvive_imagepipe.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(args):
    root = args.out.resolve()
    src, target = root / ("src-" + args.mode), root / args.mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError("Use an independent output directory")
    root.mkdir(exist_ok=True, parents=True)
    prepare(src, args.archive)
    target.mkdir(exist_ok=True)
    flags = [*FLAGS, f"--cc={args.cc}"]
    sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(root)}
    cflags, ldflags = sanitize.copy(), sanitize.copy()
    if args.mode == "vive":
        link = root / "link"
        library(link, args.core.resolve(), args.cc, args.native, flags=sanitize)
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-version3", "--enable-libvive-imagepipe"]
        cflags.append(f"-I{HERE}")
        ldflags.append(f"-L{link}")
    if cflags:
        flags.append("--extra-cflags=" + " ".join(cflags))
    if ldflags:
        flags.append("--extra-ldflags=" + " ".join(ldflags))
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{args.jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("stock", "vive"))
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    p.add_argument("--native", type=Path)
    p.add_argument("--cc", default="cc")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("-j", dest="jobs", type=int, default=1)
    build(p.parse_args())
