/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if ARCH_AARCH64 || ARCH_RISCV || (ARCH_X86 && HAVE_X86ASM)

/* The architecture initializer may replace the generic table. Preserve its
 * other assignments and reinstall the unscaled interpolation callbacks. */
static void ff_vive_vvc_fir_platform(VVCDSPContext *dsp, int depth)
{
#if ARCH_AARCH64
    ff_vvc_dsp_init_aarch64(dsp, depth);
#elif ARCH_RISCV
    ff_vvc_dsp_init_riscv(dsp, depth);
#else
    ff_vvc_dsp_init_x86(dsp, depth);
#endif
    switch (depth) {
    case 12: vvc_fir_install_12(&dsp->inter); break;
    case 10: vvc_fir_install_10(&dsp->inter); break;
    default: vvc_fir_install_8(&dsp->inter); break;
    }
}
#if ARCH_AARCH64
#undef ff_vvc_dsp_init_aarch64
#define ff_vvc_dsp_init_aarch64 ff_vive_vvc_fir_platform
#elif ARCH_RISCV
#undef ff_vvc_dsp_init_riscv
#define ff_vvc_dsp_init_riscv ff_vive_vvc_fir_platform
#else
#undef ff_vvc_dsp_init_x86
#define ff_vvc_dsp_init_x86 ff_vive_vvc_fir_platform
#endif
#endif
