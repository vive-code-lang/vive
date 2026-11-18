from fdctdsp.build import library
from . import Package


package = Package(
    "fdctdsp", "fdctdsp/ffmpeg.patch", "libavcodec/fdctdsp",
    ("fdct_integer", "fdct_selection"), library,
    ("--enable-encoder=mjpeg,mpeg2video,dvvideo,asv1,asv2",),
    additional_callers=(("libavcodec/faandct", ("fdct_faan",)),),
    configured_roots=((("ARCH_AARCH64", "HAVE_NEON"), "fdct_neon"),
                      ("HAVE_SSE2_INLINE", "fdct_sse2"),
                      ("HAVE_ALTIVEC", "fdct_altivec")),
    caller_conditions=(("libavcodec/fdctdsp", "CONFIG_FDCTDSP"),
                       ("libavcodec/faandct", "CONFIG_FAANDCT")),
)
