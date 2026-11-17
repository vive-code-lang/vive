"""Build FFmpeg's optional registered LV2 filter against Lilv."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTER = "--enable-filter=lv2"
COMPONENTS = ("--enable-lv2", FILTER, "--enable-filter=aformat,aresample,asplit,anullsink,asetnsamples,asendcmd",
              "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")
ROOTS = {
    "uris.vive": ("lv2_uri_map", "lv2_uri_index"),
    "setup.vive": ("lv2_init", "lv2_config", "lv2_close"),
    "controls.vive": ("lv2_command",),
    "frames.vive": ("lv2_frame", "lv2_request"),
    "formats.vive": ("lv2_plugin_formats",),
}


def grants(file):
    related = {
        "setup.vive": ("controls.vive", "ports.vive", "uris.vive"),
        "frames.vive": ("ports.vive",),
    }
    return tuple(HERE / name for name in (file, *related.get(file, ())))


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    headers = [*HERE.glob("*.h"), HERE.parent / "plugin_host_api.h", HERE.parent / "plugin_host_adapter.h"]
    for header in headers:
        shutil.copyfile(header, out / header.name)
    modules = [(HERE / file, names, grants(file)) for file, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "lv2_host.h", "libvive_lv2_host.a", modules,
                           ("-O3", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, feature="lv2-host",
                            programs=("ffmpeg",), version3=False)
