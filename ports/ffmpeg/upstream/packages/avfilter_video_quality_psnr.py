from avfilter.video_quality.psnr.build import DSP_ROOTS, FILTER, FILTER_ROOTS, library
from . import Package

package = Package(
    feature="video-psnr", patch="avfilter/video_quality/psnr/ffmpeg.patch", caller="libavfilter/vf_psnr",
    roots=FILTER_ROOTS, additional_callers=(("libavfilter/psnr", DSP_ROOTS),
                                          ("libavfilter/x86/vf_psnr_init", ("psnr_packed16",))),
    caller_conditions=(("libavfilter/x86/vf_psnr_init", "HAVE_X86ASM"),),
    library=library, native_options=(FILTER,),
)
