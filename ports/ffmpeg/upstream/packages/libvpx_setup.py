from pathlib import Path

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "libvpx/encode_setup"
ROOTS = ("libvpx_control", "libvpx_encoder_open", "libvpx_encoder_close")
IMAGE = "libvpx_encode_image"
CALLER = "libavcodec/libvpxenc"
VP9 = "CONFIG_LIBVPX_VP9_ENCODER"


def library(out, native, cc, runtime):
    source = HERE / "encoder.vive"
    trusted = tuple(HERE / f"{name}.vive" for name in ("encoder", "rates", "controls"))
    return archive_exports(out, native, runtime, cc, "vive_libvpx_setup.h", "libvive_libvpx_setup.a",
                           [(source, ROOTS + (IMAGE,), trusted)], headers=(*HERE.glob("*host.h"),
                           HERE.parent / "image_formats.h"), generated_header=True)


package = Package("libvpx-setup", "libvpx/encode_setup/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-encoder=libvpx_vp8,libvpx_vp9",),
                  configured_roots=((VP9, IMAGE),),
                  caller_conditions=((CALLER, ("CONFIG_LIBVPX_VP8_ENCODER", VP9)),),
                  native_pkgconfig=(("--enable-libvpx", "vpx"),))
