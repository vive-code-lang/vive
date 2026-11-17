from pnm.build import CALLERS, FAMILY, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(
    feature="pnm", patch="pnm/ffmpeg.patch", caller="libavcodec/pnm",
    roots=CALLERS["pnm"], library=library,
    additional_callers=tuple(("libavcodec/" + unit, roots) for unit, roots in CALLERS.items() if unit != "pnm"),
    native_options=("--enable-parser=pnm", "--enable-decoder=" + FAMILY, "--enable-encoder=" + FAMILY),
)
