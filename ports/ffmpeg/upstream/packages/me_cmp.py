from me_cmp.build import FLAGS, GPL, GROUPS, library
from . import Package, external_archive, roots

package = Package("me-cmp", "me_cmp/ffmpeg.patch", "libavcodec/me_cmp", roots(GROUPS),
                  external_archive(library), FLAGS, configured_roots=(("CONFIG_GPL", GPL),),
                  caller_conditions=(("libavcodec/me_cmp", "CONFIG_ME_CMP"),))
