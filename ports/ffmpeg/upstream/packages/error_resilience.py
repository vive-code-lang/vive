from error_resilience.build import FLAGS, GROUPS, library
from . import Package, external_archive, roots

package = Package("error-resilience", "error_resilience/ffmpeg.patch", "libavcodec/error_resilience",
                  roots(GROUPS), external_archive(library), FLAGS,
                  caller_conditions=(("libavcodec/error_resilience", "CONFIG_ERROR_RESILIENCE"),))
