"""Build the checked LADSPA host against a selected LADSPA SDK."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "frames.vive": ("ladspa_filter", "ladspa_request", "ladspa_shift_plane"),
    "configure.vive": ("ladspa_connect", "ladspa_config_output"),
    "formats.vive": ("ladspa_plugin_formats",),
    "controls.vive": ("ladspa_latency", "ladspa_print", "ladspa_command"),
    "registry.vive": ("ladspa_init", "ladspa_uninit", "ladspa_search", "ladspa_options"),
}
FILTER = "--enable-filter=ladspa"
COMPONENTS = ("--enable-ladspa", FILTER, "--enable-filter=aresample,aformat,asetnsamples,asetpts,abuffer,abuffersink",
              "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in (*HERE.glob("*.h"), *HERE.parent.glob("plugin_host_*.h")):
        shutil.copyfile(header, out / header.name)
    modules = []
    for name, roots in ROOTS.items():
        source = HERE / name
        grants = (source, HERE / "controls.vive") if name == "registry.vive" else (source,)
        modules.append((source, roots, grants))
    return archive_exports(out, native, core / "runtime", cc, "ladspa_host.h",
                           "libvive_ladspa.a", modules,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
