"""Both libavcodec registrations of the ProRes AW software encoder."""
from prores.aw_encoder.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package(
    feature="prores-aw", patch="prores/aw_encoder/ffmpeg.patch",
    caller="libavcodec/proresenc_anatoliy", roots=ROOTS, library=external_archive(LIBRARY.build),
    native_options=("--enable-encoder=prores,prores_aw", "--enable-decoder=prores"),
)
