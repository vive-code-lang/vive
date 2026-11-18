from avdevice.build import MODULES, library
from . import Package

package = Package(
    feature="avdevice",
    patch="avdevice/ffmpeg.patch",
    caller="libavdevice/alldevices",
    roots=("device_register", "device_next"),
    additional_callers=(("libavdevice/avdevice", MODULES["dispatch"]),
                        ("libavdevice/utils", MODULES["input_context"])),
    library=library,
    native_options=("--enable-avdevice", "--enable-indev=lavfi", "--enable-filter=anullsrc,color"),
)
