from ffv1.syntax.build import FLAGS, GROUPS, library
from . import Package, external_archive

package = Package("ffv1-syntax", "ffv1/syntax/ffmpeg.patch", "libavcodec/ffv1_parse",
                  tuple(root for _, group, _ in GROUPS for root in group), external_archive(library), FLAGS)
