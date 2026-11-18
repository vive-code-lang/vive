from avdevice.oss.build import MODULES, library
from . import Package

package = Package(feature="oss-device", patch="avdevice/oss/ffmpeg.patch", caller="libavdevice/oss",
                  roots=("oss_open", "oss_close"), library=library,
                  additional_callers=(("libavdevice/oss_dec", MODULES["capture"]),
                                      ("libavdevice/oss_enc", MODULES["playback"])),
                  caller_conditions=(("libavdevice/oss", "CONFIG_OSS_INDEV"), ("libavdevice/oss", "CONFIG_OSS_OUTDEV"),
                                     ("libavdevice/oss_dec", "CONFIG_OSS_INDEV"),
                                     ("libavdevice/oss_enc", "CONFIG_OSS_OUTDEV")),
                  native_options=("--enable-indev=oss", "--enable-outdev=oss"))
