from avutil.digest.build import HMAC_ROOTS, ROOTS, library
from . import Package

package = Package("digest", "avutil/digest/ffmpeg.patch", "libavutil/hash", ROOTS, library,
                  ("--enable-muxer=hash,framehash,framemd5,streamhash",),
                  additional_callers=(("libavutil/hmac", (*HMAC_ROOTS, "digest_feed", "hash_drop")),))
