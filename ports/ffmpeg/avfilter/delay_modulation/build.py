"""Build the registered FFmpeg audio phaser, flanger and chorus."""
import os
from pathlib import Path
import shutil
import subprocess

from avfilter.modulation import build as oscillator
from avutil.local_exports import archive_exports
from upstream.build import prepare
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "chorus.vive": ("chorus_space", "chorus_parse", "chorus_counts", "chorus_setup", "chorus_row", "chorus_pts", "chorus_drain"),
    "frame.vive": ("delay_effect_frame",),
    "phaser.vive": ("phaser_setup", "phaser_warnings", "phaser_row"),
    "flanger.vive": ("flanger_setup", "flanger_gains", "flanger_row"),
}
FILTERS = "--enable-filter=aphaser,flanger,chorus"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asplit,anullsink",
           "--enable-demuxer=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le,wav",
           "--enable-decoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
           "--enable-encoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
           "--enable-muxer=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le,framecrc,wav")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(exist_ok=True, parents=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    std = core / "std"
    conversion = std / "native/float_to_int.vive"
    groups = [(HERE/source, names, (HERE/source, std/"ambient_f32.vive", std/"ambient_f64.vive", conversion))
              for source, names in ROOTS.items()]
    return archive_exports(out, native, core/"runtime", cc, "delay_modulation.h",
                           "libvive_delay_modulation.a", groups, ("-O3", "-fno-fast-math",
                           "-frounding-math", *flags), asm_modules={HERE/"phaser.vive": (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


def build_registered(args):
    options = OPTIONS
    if args.mode == "vive":
        # The existing FFmpeg waveform ABI has a checked provider of its own.
        # Include it here as well as in the combined application build.
        out = args.out.resolve()
        source = out / "src-vive"
        out.mkdir(exist_ok=True, parents=True)
        prepare(source, args.archive.resolve())
        dependency = oscillator.HERE / "ffmpeg.patch"
        env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
        if subprocess.run(["git", "apply", "--reverse", "--check", dependency], cwd=source,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", dependency], cwd=source, env=env, check=True)
        options = (*options, "--enable-libvive-modulation")

    def providers(link, core, native, cc, flags, local):
        oscillator.build_library(link, core, native, cc, flags, local)
        return build_library(link, core, native, cc, flags, local)

    annexb_build.registered(args, HERE, options, providers, version3=False, programs=("ffmpeg",))


if __name__ == "__main__":
    build_registered(annexb_build.options(HERE, __doc__))
