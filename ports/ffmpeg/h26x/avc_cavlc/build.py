"""Build the registered H.264 macroblock-layer CAVLC decoder."""
from pathlib import Path
from shutil import copyfile
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("avc_cavlc_decode",)
FLAGS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, compiler, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_avc_cavlc_mb.h", "avc_cavlc_adapter.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    source = HERE / "macroblock.vive"
    descriptors = HERE.parent / "avc_macroblock.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_avc_cavlc_mb.h", "libvive_avc_cavlc.a",
                           [(source, ROOTS, (source,)), (descriptors, ("avc_cavlc_pcm_bits",), ())], flags,
                           procedures={"avc_cavlc_pcm_bits": "avc_pcm_bits"})


def registered(args):
    from upstream.build import prepare
    from upstream.media_build import apply_patches
    from h264_entropy.build import archive
    from upstream.packages.h264_cavlc_intra import package as intra
    from upstream.packages.h264_cavlc_inter import package as inter
    from upstream.packages.h264_cavlc_residual import package as residual

    port = HERE.parents[1]
    out, core = args.out.resolve(), args.core.resolve()
    out.mkdir(exist_ok=True, parents=True)
    archive_path = args.archive.resolve()
    stock, source = out / "src-stock", out / ("src-" + args.mode)
    prepare(stock, archive_path)
    prepare(source, archive_path)
    target = out / args.mode
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = [*annexb_build.COMMON, *FLAGS, "--enable-version3", "--cc=" + args.cc]
    if args.mode == "vive":
        deps = [intra, inter, residual]
        options = [("h264-cavlc", port / "h264_entropy/ffmpeg.patch"),
                   *((p.feature, port / p.patch) for p in deps),
                   ("avc-cavlc", HERE / "ffmpeg.patch")]
        features = {name: os.path.relpath(patch.with_suffix(""), port / "upstream")
                    for name, patch in options}
        apply_patches(stock, source, out, features=features, patches=[patch for _, patch in options])
        link = out / "link"
        native = args.native or core / ".lake/build/bin/nativeC"
        archive(native, core / "runtime", args.cc, link)
        for dep in deps:
            dep.library(link, native, args.cc, core / "runtime")
        library(link, native, args.cc, core / "runtime")
        flags += ["--enable-libvive-" + x for x, _ in options]
        flags += [f"--extra-cflags=-I{link} -I{port / 'h264_entropy'}", f"--extra-ldflags=-L{link}"]
    subprocess.run([source / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{args.jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)


if __name__ == "__main__":
    registered(annexb_build.options(HERE, __doc__))
