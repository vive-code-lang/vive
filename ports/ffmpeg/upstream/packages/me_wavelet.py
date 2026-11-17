from me_wavelet.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("me-wavelet", "me_wavelet/ffmpeg.patch", "libavcodec/snow_dwt",
                  roots(ROOTS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/snow_dwt", "CONFIG_SNOW_ENCODER"),
                                     ("libavcodec/snow_dwt", "CONFIG_SNOW_DECODER")))
