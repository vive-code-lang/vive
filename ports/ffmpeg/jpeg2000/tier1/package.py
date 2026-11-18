"""JPEG 2000 MQ arithmetic coding and classical codeblock reconstruction."""
from jpeg2000.tier1.build import DECODER, MQ_COMMON, MQ_DECODE, MQ_ENCODE, NATIVE
from upstream.packages import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package(
    "j2k-tier1", "jpeg2000/tier1/ffmpeg.patch", "libavcodec/jpeg2000dec",
    DECODER, library, ("--enable-decoder=jpeg2000", "--enable-encoder=jpeg2000"),
    additional_callers=(("libavcodec/mqc", MQ_COMMON), ("libavcodec/mqcdec", MQ_DECODE),
                        ("libavcodec/mqcenc", MQ_ENCODE)),
    caller_conditions=(("libavcodec/jpeg2000dec", "CONFIG_JPEG2000_DECODER"),
                       ("libavcodec/mqcdec", "CONFIG_JPEG2000_DECODER"),
                       ("libavcodec/mqcenc", "CONFIG_JPEG2000_ENCODER"),
                       ("libavcodec/mqc", ("CONFIG_JPEG2000_DECODER", "CONFIG_JPEG2000_ENCODER"))))
