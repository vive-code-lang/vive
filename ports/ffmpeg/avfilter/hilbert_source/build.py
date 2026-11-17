"""Build the checked windowed Hilbert source in registered FFmpeg."""
from pathlib import Path
import shutil

from avfilter.fir_sources.support import add_window_math, install_headers
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
DRIVER = ("hilbertsrc_activate", "hilbertsrc_formats", "hilbertsrc_copy")
HILBERT = ("hilbert_odd", "hilbert_impulse")
FILTERS = "--enable-filter=hilbert"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    install_headers(out)
    for name in ("hilbert_source.h", "hilbert_source_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    stream = HERE / "stream.vive"
    impulse = HERE / "hilbert.vive"
    window = HERE.parent / "fir_sources/window.vive"
    bessel = HERE.parents[1] / "avutil/bessel/bessel.vive"
    archive = archive_exports(
        out, native, core / "runtime", cc, "hilbert_source.h", "libvive_hilbert_source.a",
        ((stream, DRIVER, (stream,)), (impulse, HILBERT, (impulse, window, bessel))),
        ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
    )
    return add_window_math(archive, cc, flags)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
