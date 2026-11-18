"""Scalar orchestrators and numerical kernels used by libavutil's transform registry."""
from avutil.tx_codelets.build import CALLERS, FUSED, X86_FIXED, X86_RADIX, X86_PFA, library
from . import Package

caller, roots = CALLERS[0]
package = Package("tx-codelets", "avutil/tx_codelets/ffmpeg.patch", caller, roots, library,
                  additional_callers=CALLERS[1:], native_patches=("dct-difference.patch", "rdft-q31-butterfly.patch", "x86-mdct.patch", "x86-fft.patch"),
                  caller_conditions=(("libavutil/x86/tx_float_init", "HAVE_X86ASM"),),
                  caller_features=(("libavutil/x86/tx_float_init", "HAVE_X86ASM", X86_FIXED),
                                   ("libavutil/x86/tx_float_init", ("ARCH_X86_64", "HAVE_X86ASM"),
                                    (*FUSED, "tx_fft_mdct_naive_init_f32", *X86_RADIX, *X86_PFA)),))
