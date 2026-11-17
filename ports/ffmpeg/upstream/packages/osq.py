from osq.build import CODEC_ROOTS, FLAGS, FORMAT_ROOTS, build
from . import Package, external_archive


package = Package("osq", "osq/ffmpeg.patch", "libavcodec/osq", CODEC_ROOTS, external_archive(build),
                  FLAGS, additional_callers=(("libavformat/osq", FORMAT_ROOTS),))
