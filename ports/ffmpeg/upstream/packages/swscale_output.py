from swscale.output.build import ROOTS, library
from swscale.output.x86.metadata import ROOTS as X86
from . import Package

ARM_TAIL = "sws_arm_unsigned_tail"
PACKED_X86 = "sws_out_rgb_eighths"
POWER = ("sws_out_rgb_power", "sws_power_plane", "sws_power_yuv_422")
OUTPUT = tuple(name for name in ROOTS if name not in (*X86, ARM_TAIL, PACKED_X86, *POWER))
X86_CALLER = "libswscale/x86/swscale"
PLANE = ("sws_out_plane_single", "sws_out_plane_rows")
FEATURES = (
    ("HAVE_MMXEXT_EXTERNAL", ("sws_x86_fast_plane",)),
    ("HAVE_SSE3_EXTERNAL", ("sws_x86_fast_plane",)),
    ("HAVE_AVX2_EXTERNAL", ("sws_x86_fast_plane",)),
    ("HAVE_SSE2_EXTERNAL", (*PLANE, "sws_x86_centered_single")),
    ("HAVE_SSE4_EXTERNAL", PLANE),
    ("HAVE_AVX_EXTERNAL", PLANE),
    (("HAVE_MMXEXT_EXTERNAL", "ARCH_X86_32", "!HAVE_ALIGNED_STACK"), ("sws_out_plane_rows",)),
    (("HAVE_AVX2_EXTERNAL", "ARCH_X86_64"), ("sws_x86_interleaved",)),
    ("HAVE_MMXEXT_INLINE", ("sws_x86_yuyv",)),
)

package = Package(feature="swscale-output", patch="swscale/output/ffmpeg.patch",
                  caller="libswscale/output", roots=OUTPUT, library=library,
                  configured_roots=(("ARCH_AARCH64", ARM_TAIL), ("ARCH_X86", PACKED_X86),
                                    *((("ARCH_PPC", "HAVE_ALTIVEC"), root) for root in POWER)),
                  additional_callers=((X86_CALLER, ()),),
                  caller_conditions=((X86_CALLER, "ARCH_X86"),),
                  caller_features=tuple((X86_CALLER, flags, roots) for flags, roots in FEATURES),
                  native_patches=("filter-layout.patch", "loongarch/short-row.patch"),
                  native_options=("--enable-filter=scale,format",))
