/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if !USE_FIXED && ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif !USE_FIXED && ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

#if !USE_FIXED && (ARCH_AARCH64 || (ARCH_X86 && HAVE_X86ASM))
static void sbrdsp_cpu_noise(SBRDSPContext *s)
{
    s->hf_apply_noise[0] = sbr_hf_noise_cpu0;
    s->hf_apply_noise[1] = sbr_hf_noise_cpu1;
    s->hf_apply_noise[2] = sbr_hf_noise_cpu2;
    s->hf_apply_noise[3] = sbr_hf_noise_cpu3;
}
#endif

#if !USE_FIXED && ARCH_AARCH64
av_cold void ff_sbrdsp_init_aarch64(SBRDSPContext *s)
{
    if (!have_neon(av_get_cpu_flags()))
        return;
    s->sum64x5 = sbr_sum64x5_c;
    s->sum_square = sbr_sum_square_neon_checked;
    s->neg_odd_64 = sbr_neg_odd_64_c;
    s->qmf_pre_shuffle = sbr_qmf_pre_shuffle_c;
    s->qmf_post_shuffle = sbr_qmf_post_shuffle_c;
    s->qmf_deint_neg = sbr_qmf_deint_neg_c;
    s->qmf_deint_bfly = sbr_qmf_deint_bfly_c;
    s->autocorrelate = sbr_autocorrelate_neon_checked;
    s->hf_gen = sbr_hf_gen_cpu;
    s->hf_g_filt = sbr_hf_g_filt_c;
    sbrdsp_cpu_noise(s);
}
#elif !USE_FIXED && ARCH_X86 && HAVE_X86ASM
av_cold void ff_sbrdsp_init_x86(SBRDSPContext *s)
{
    int flags = av_get_cpu_flags();
    if (EXTERNAL_SSE(flags)) {
        s->sum64x5 = sbr_sum64x5_sse_checked;
        s->sum_square = sbr_sum_square_sse_checked;
        s->neg_odd_64 = sbr_neg_odd_64_c;
        s->qmf_post_shuffle = sbr_qmf_post_shuffle_c;
        s->qmf_deint_neg = sbr_qmf_deint_neg_c;
        s->autocorrelate = sbr_autocorrelate_sse_checked;
        s->hf_gen = sbr_hf_gen_cpu;
        s->hf_g_filt = sbr_hf_g_filt_c;
    }
    if (EXTERNAL_SSE2(flags)) {
        s->qmf_deint_bfly = sbr_qmf_deint_bfly_c;
        s->qmf_pre_shuffle = sbr_qmf_pre_shuffle_c;
        sbrdsp_cpu_noise(s);
    }
}
#endif
