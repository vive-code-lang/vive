"""The native JPEG 2000 decoder's HT codeblock path."""
from jpeg2000.ht.build import GROUPS, NATIVE
from . import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package("j2k-ht", "jpeg2000/ht/ffmpeg.patch", "libavcodec/jpeg2000htdec",
                  tuple(name for _, names, _ in GROUPS for name in names),
                  library, ("--enable-decoder=jpeg2000",))
