"""Build the fractional-delay FIR source and checked impulse-frame operations."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build
from .support import add_window_math, install_headers

HERE = Path(__file__).resolve().parent
DRIVER = ("fir_coeff_activate", "fir_coeff_formats", "fir_coeff_copy")
DELAY = ("delay_taps", "delay_impulse", "delay_frame")
FILTERS = "--enable-filter=afdelaysrc"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample", "--enable-encoder=pcm_f32le",
              "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    install_headers(out)
    for name in ("fir_sources.h", "delay_source.h"):
        shutil.copyfile(HERE / name, out / name)
    groups = [(HERE / module, roots, (HERE / module,))
              for module, roots in (("driver.vive", DRIVER), ("delay.vive", DELAY))]
    archive = archive_exports(out, native, core / "runtime", cc, "fir_sources.h",
                              "libvive_fir_sources.a", groups,
                              ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags))
    return add_window_math(archive, cc, flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
