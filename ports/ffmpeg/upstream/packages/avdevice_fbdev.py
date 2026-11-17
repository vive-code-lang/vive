from avdevice.fbdev.build import MODULES, library
from . import Package

package = Package(
    feature="fbdev-device", patch="avdevice/fbdev/ffmpeg.patch", caller="libavdevice/fbdev_common",
    roots=("fbdev_pixel", *MODULES["device"]), library=library,
    additional_callers=(("libavdevice/fbdev_dec", ("fbdev_copy", *MODULES["capture"])),
                        ("libavdevice/fbdev_enc", ("fbdev_draw", *MODULES["playback"]))),
    caller_conditions=(("libavdevice/fbdev_common", "CONFIG_FBDEV_INDEV"),
                       ("libavdevice/fbdev_common", "CONFIG_FBDEV_OUTDEV"),
                       ("libavdevice/fbdev_dec", "CONFIG_FBDEV_INDEV"),
                       ("libavdevice/fbdev_enc", "CONFIG_FBDEV_OUTDEV")),
    native_options=("--enable-indev=fbdev", "--enable-outdev=fbdev"),
)
