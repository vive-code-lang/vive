from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "h26x/openh264"
TRACE = ("oh_log_level",)
DECODE = ("oh_decoder_open", "oh_decoder_frame")
ENCODE = ("oh_aspect_id", "oh_rate", "oh_profile", "oh_slices", "oh_signal", "oh_payload",
          "oh_encoder_open", "oh_encoder_frame", "oh_encoder_close")
DEC = "CONFIG_LIBOPENH264_DECODER"
ENC = "CONFIG_LIBOPENH264_ENCODER"
UNIT = "libavcodec/libopenh264"


def library(out, native, cc, runtime):
    groups = [(HERE / f"{name}.vive", roots, True)
              for name, roots in (("trace", TRACE), ("decoder", DECODE), ("encoder", ENCODE))]
    return archive_exports(out, native, runtime, cc, "vive_openh264.h", "libvive_openh264.a",
                           groups, headers=HERE.glob("*_adapter.h"), generated_header=True)


package = Package("openh264", "h26x/openh264/ffmpeg.patch", UNIT, TRACE, library,
                  ("--enable-encoder=libopenh264", "--enable-decoder=libopenh264"),
                  additional_callers=((UNIT+"enc",ENCODE),(UNIT+"dec",DECODE)),
                  caller_conditions=((UNIT,(DEC,ENC)),(UNIT+"enc",ENC),(UNIT+"dec",DEC)),
                  native_pkgconfig=(("--enable-libopenh264","openh264"),))
