from dca.fixed.build import LIBRARY
from . import Package


def library(link, compiler, cc, runtime):
    return LIBRARY.build(link, runtime.parent, compiler, cc, local_exports=False)


def roots(*names):
    return tuple("dca_" + name for name in names)


package = Package(
    feature="dca-fixed", patch="dca/fixed/ffmpeg.patch", caller="libavcodec/dcaenc",
    roots=roots("clip23", "mul32", "normalize", "history"), library=library,
    additional_callers=(
        ("libavcodec/dca_core", roots("clip23", "mul16", "mul23", "mul31", "norm13", "normalize")),
        ("libavcodec/dca_xll", roots("clip23", "mul15", "mul16", "norm16")),
        ("libavcodec/dcaadpcm", roots("clip23", "mul32", "norm13", "normalize")),
        ("libavcodec/dcadct", roots("clip23", "mul23", "norm23")),
        ("libavcodec/dcadsp", roots("clip23", "mul15", "mul16", "mul17", "mul22", "mul23", "norm23")),
        ("libavcodec/synth_filter", roots("clip23", "norm20", "norm21"))),
    native_options=("--enable-decoder=dca", "--enable-encoder=dca", "--enable-parser=dca",
                    "--enable-demuxer=dts", "--enable-muxer=dts"),
    native_patches=("native-lfe-history.patch",),
)
