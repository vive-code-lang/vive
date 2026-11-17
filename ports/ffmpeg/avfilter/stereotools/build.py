"""Build FFmpeg's registered stereo matrix and delay processor."""
from pathlib import Path
import os
import shutil
import subprocess

from avfilter.stereo_effects import build as stereo

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"plan.vive": ("stereotools_ring", "stereotools_plan", "stereotools_command"), "process.vive": ("stereotools_process",)}
FILTER = "--enable-filter=stereotools"
FLAGS = (FILTER, "--enable-filter=asetnsamples,aresample,asendcmd,asplit,anullsink",
         "--enable-demuxer=pcm_f64le,pcm_f32le,wav", "--enable-decoder=pcm_f64le,pcm_f32le,pcm_s16le",
         "--enable-encoder=pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f64le,framecrc,wav")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, (*flags, "-ffp-contract=on"),
                                False, ROOTS, "stereotools.h", "VIVE_STEREOTOOLS_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)

    def libraries(out, core, native, cc, flags, local):
        stereo.build_library(out, core, native, cc, flags, local)
        return build_library(out, core, native, cc, flags, local)

    flags = FLAGS
    if args.mode == "vive":
        out = args.out.resolve()
        out.mkdir(parents=True, exist_ok=True)
        src = out / "src-vive"
        stock = out / "src-stock"
        for tree in (stock, src):
            annexb_build.prepare(tree, args.archive.resolve())
        # Both providers patch configure. Restore the affected generated source
        # files from stock so either patch can be edited and the build rerun.
        patches = (stereo.HERE / "ffmpeg.patch", HERE / "ffmpeg.patch")
        files = {line[6:] for patch in patches for line in patch.read_text().splitlines()
                 if line.startswith("+++ b/")}
        for file in files:
            if (stock / file).is_file():
                shutil.copyfile(stock / file, src / file)
            else:
                (src / file).unlink(missing_ok=True)
        env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
        subprocess.run(["git", "apply", patches[0]], cwd=src, env=env, check=True)
        flags = (*flags, "--enable-libvive-stereo-effects")
    annexb_build.registered(args, HERE, flags, libraries, programs=("ffmpeg",), version3=False)
