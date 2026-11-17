from avfilter.compand.build import FILTERS, ROOTS, library
from . import Package

single = ROOTS["single_setup.vive"] + ROOTS["single_frames.vive"] + ROOTS["samples.vive"]
multi = tuple(root for source, roots in ROOTS.items() if source.startswith("multi/") for root in roots)

package = Package(
    feature="compand",
    patch="avfilter/compand/ffmpeg.patch",
    caller="libavfilter/af_compand",
    roots=single,
    library=library,
    native_options=(FILTERS,),
    additional_callers=(("libavfilter/af_mcompand", ("compand_curve", *multi)),),
    caller_conditions=(("libavfilter/af_compand", "CONFIG_COMPAND_FILTER"),
                       ("libavfilter/af_mcompand", "CONFIG_MCOMPAND_FILTER")),
)
