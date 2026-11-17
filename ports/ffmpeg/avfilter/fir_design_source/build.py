"""Build the checked frequency-response FIR coefficient source in registered FFmpeg."""
from pathlib import Path
import shutil

from avfilter.fir_sources.support import add_window_math, install_headers
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FIR = HERE.parent / "fir_sources"
DESIGN = ("fir_design_init", "fir_design_config", "fir_design_points",
          "fir_design_spectrum", "fir_design_taps")
STREAM = ("afirsrc_activate", "afirsrc_formats", "afirsrc_copy")
ROOTS = (*DESIGN, *STREAM, "afirsrc_window")
FILTERS = "--enable-filter=afirsrc"
COMPONENTS = (FILTERS, "--enable-filter=afireqsrc,aformat,aresample",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    install_headers(out)
    for header in (HERE / "fir_design_source.h", HERE / "fir_design_adapter.h", FIR / "vive_fir_points.h"):
        shutil.copyfile(header, out / header.name)
    design, stream, window = HERE / "design.vive", HERE / "stream.vive", FIR / "window.vive"
    groups = ((design, DESIGN, (design,)), (stream, STREAM, (stream,)),
              (window, ("afirsrc_window",), (window, HERE.parents[1] / "avutil/bessel/bessel.vive")))
    archive = archive_exports(out, native, core / "runtime", cc, "fir_design_source.h",
                              "libvive_fir_design_source.a", groups,
                              ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                              procedures={"afirsrc_window": "fir_window"})
    return add_window_math(archive, cc, flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
