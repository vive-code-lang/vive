from adpcm.vima.build import FLAGS, ROOTS, library
from . import Package, external_archive

package = Package(feature="vima", patch="adpcm/vima/ffmpeg.patch", caller="libavcodec/vima",
                  roots=ROOTS["decode.vive"], library=external_archive(library), native_options=tuple(FLAGS))
