"""Build registered FFmpeg with the checked equalizer impulse-response source."""
from pathlib import Path
import shutil

from avfilter.fir_sources.support import install_headers
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FIR = HERE.parent / "fir_sources"
GROUPS = {"setup.vive": ("fir_eq_config",), "response.vive": ("fir_eq_bands", "fir_eq_response"),
          "stream.vive": ("afireqsrc_activate", "afireqsrc_formats", "afireqsrc_copy")}
ROOTS = tuple(root for names in GROUPS.values() for root in names)
FILTERS = "--enable-filter=afireqsrc"
COMPONENTS = (FILTERS, "--enable-filter=afirsrc,aformat,aresample",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    install_headers(out)
    for header in (HERE / "fir_eq_source.h", HERE / "fir_eq_adapter.h", FIR / "vive_fir_points.h"):
        shutil.copyfile(header, out / header.name)
    groups = [(HERE / module, roots, (HERE / module,)) for module, roots in GROUPS.items()]
    return archive_exports(out, native, core / "runtime", cc, "fir_eq_source.h",
                           "libvive_fir_eq_source.a", groups,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
