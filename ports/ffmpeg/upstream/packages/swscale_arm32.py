"""Register the ARM32 NEON direct YUV/RGBA converters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/arm32"
ROOTS = ("sws_arm_yuv_rgb", "sws_arm_rgba_nv12")
CALLER = "libswscale/arm/swscale_unscaled"


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in DIRECTORY.glob("*.h"):
        copyfile(header, out / header.name)
    copyfile(DIRECTORY.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(DIRECTORY.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    groups = []
    for name, root in zip(("yuv_rgb", "rgba_nv12"), ROOTS):
        source = DIRECTORY / (name + ".vive")
        groups.append((source, (root,), (source,)))
    return archive_exports(out, native, runtime, cc, "vive_arm32_reverse.h", "libvive_sws_arm32.a", groups)


package = Package("swscale-arm32", "swscale/arm32/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-filter=scale,format",), native_patches=("rgba-store.patch",),
                  caller_conditions=((CALLER, ("ARCH_ARM", "HAVE_AS_DN_DIRECTIVE")),))
