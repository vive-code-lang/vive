from bsf.picture_metadata.build import DV, HAP, PRORES, library
from . import Package

package = Package(
    feature="picture-metadata", patch="bsf/picture_metadata/ffmpeg.patch",
    caller="libavcodec/bsf/prores_metadata", roots=PRORES, library=library,
    additional_callers=(("libavcodec/bsf/hapqa_extract", HAP),
                        ("libavcodec/bsf/dv_error_marker", DV)),
    native_options=("--enable-bsf=prores_metadata,hapqa_extract,dv_error_marker",),
)
