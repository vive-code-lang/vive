/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vvc_alf_adapter.h"

/* The native initializer also selects functions for the decoder's independent
 * inter, intra and deblocking tables. Preserve those selections. */
#if ARCH_AARCH64
#define FF_ALF_ARCH ff_vvc_dsp_init_aarch64
#elif ARCH_RISCV
#define FF_ALF_ARCH ff_vvc_dsp_init_riscv
#elif ARCH_X86 && HAVE_X86ASM
#define FF_ALF_ARCH ff_vvc_dsp_init_x86
#endif

#ifdef FF_ALF_ARCH
static void ff_vive_vvc_platform_with_alf(VVCDSPContext *dsp, int depth)
{
    FF_ALF_ARCH(dsp, depth);
    ff_vive_vvc_alf_init(&dsp->alf, depth);
}
#undef FF_ALF_ARCH
#if ARCH_AARCH64
#define ff_vvc_dsp_init_aarch64 ff_vive_vvc_platform_with_alf
#elif ARCH_RISCV
#define ff_vvc_dsp_init_riscv ff_vive_vvc_platform_with_alf
#elif ARCH_X86 && HAVE_X86ASM
#define ff_vvc_dsp_init_x86 ff_vive_vvc_platform_with_alf
#endif
#endif
