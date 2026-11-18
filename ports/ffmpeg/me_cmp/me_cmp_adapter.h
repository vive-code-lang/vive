/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_ME_CMP_LOCAL
#include VIVE_ME_CMP_LOCAL
#else
#include "vive_me_cmp.h"
#endif
#include "pixels_adapter.h"
#include "metrics_adapter.h"
#include "encoder_adapter.h"

#define ME_TILES(name, worker) \
static int name(ME_CMP_ARGS) { return me_tile_score(worker, ctx, a, b, stride, h); }
ME_TILES(hadamard8_diff16_c, hadamard8_diff8x8_c)
ME_TILES(hadamard8_intra16_c, hadamard8_intra8x8_c)
ME_TILES(dct_sad16_c, dct_sad8x8_c)
ME_TILES(dct_max16_c, dct_max8x8_c)
ME_TILES(quant_psnr16_c, quant_psnr8x8_c)
ME_TILES(rd16_c, rd8x8_c)
ME_TILES(bit16_c, bit8x8_c)
#if CONFIG_GPL
ME_TILES(dct264_sad16_c, dct264_sad8x8_c)
#endif
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
ME_TILES(hadamard8_diff16_saturated, hadamard8_diff8x8_saturated)
#endif
#undef ME_TILES

av_cold int ff_set_cmp(const MECmpContext *c, me_cmp_func *cmp, int flags, int mpvenc)
{
    static const me_cmp_func zero[6] = {zero_cmp, zero_cmp, zero_cmp, zero_cmp, zero_cmp, zero_cmp};
    const me_cmp_func *const bank[] = {
        [FF_CMP_SAD] = c->sad, [FF_CMP_SSE] = c->sse, [FF_CMP_SATD] = c->hadamard8_diff,
        [FF_CMP_DCT] = c->dct_sad, [FF_CMP_PSNR] = c->quant_psnr, [FF_CMP_BIT] = c->bit,
        [FF_CMP_RD] = c->rd, [FF_CMP_ZERO] = zero, [FF_CMP_VSAD] = c->vsad,
        [FF_CMP_VSSE] = c->vsse, [FF_CMP_NSSE] = c->nsse, [FF_CMP_W53] = c->w53,
        [FF_CMP_W97] = c->w97, [FF_CMP_DCTMAX] = c->dct_max,
        [FF_CMP_DCT264] = c->dct264_sad, [FF_CMP_MEDIAN_SAD] = c->median_sad,
    };
    uint64_t kind, valid;
    vive_me_metric_select(flags, !!mpvenc, CONFIG_SNOW_DECODER || CONFIG_SNOW_ENCODER,
                          CONFIG_GPL, &kind, &valid);
    if (!valid) {
        av_log(NULL, AV_LOG_ERROR, "invalid cmp function selection\n");
        return AVERROR(EINVAL);
    }
    memcpy(cmp, bank[kind], sizeof(zero));
    return 0;
}

static av_cold void vive_me_cmp_portable(MECmpContext *c, AVCodecContext *avctx)
{
    *c = (MECmpContext) {
        .sum_abs_dctelem = sum_abs_dctelem_c,
        .pix_abs = {{pix_abs16_c, pix_abs16_x2_c, pix_abs16_y2_c, pix_abs16_xy2_c},
                    {pix_abs8_c, pix_abs8_x2_c, pix_abs8_y2_c, pix_abs8_xy2_c}},
        .sad = {pix_abs16_c, pix_abs8_c},
        .sse = {sse16_c, sse8_c, sse4_c},
        .median_sad = {pix_median_abs16_c, pix_median_abs8_c},
        .hadamard8_diff = {hadamard8_diff16_c, hadamard8_diff8x8_c,
                           [4] = hadamard8_intra16_c, hadamard8_intra8x8_c},
        .dct_sad = {dct_sad16_c, dct_sad8x8_c},
        .dct_max = {dct_max16_c, dct_max8x8_c},
#if CONFIG_GPL
        .dct264_sad = {dct264_sad16_c, dct264_sad8x8_c},
#endif
        .quant_psnr = {quant_psnr16_c, quant_psnr8x8_c}, .rd = {rd16_c, rd8x8_c},
        .bit = {bit16_c, bit8x8_c}, .nsse = {nsse16_c, nsse8_c},
        .vsad = {vsad16_c, vsad8_c, [4] = vsad_intra16_c, vsad_intra8_c},
        .vsse = {vsse16_c, vsse8_c, [4] = vsse_intra16_c, vsse_intra8_c},
    };
#if CONFIG_SNOW_DECODER || CONFIG_SNOW_ENCODER
    ff_dsputil_init_dwt(c);
#endif
#if ARCH_X86 && HAVE_X86ASM
    /* These original x86 callbacks define different scores. Select their
     * arithmetic here; Clang still chooses the instructions for each worker. */
    int flags = av_get_cpu_flags();
    if (EXTERNAL_SSE2(flags) || EXTERNAL_SSSE3(flags)) {
        c->sum_abs_dctelem = sum_abs_dctelem_saturated;
        c->hadamard8_diff[0] = hadamard8_diff16_saturated;
        c->hadamard8_diff[1] = hadamard8_diff8x8_saturated;
    }
    if (!(avctx->flags & AV_CODEC_FLAG_BITEXACT)) {
        if (EXTERNAL_MMXEXT(flags)) {
            c->pix_abs[1][3] = me_xy_approx8;
            c->vsad[1] = me_vsad_approx8;
        }
        if (EXTERNAL_SSE2(flags)) {
            c->pix_abs[0][3] = me_xy_approx16;
            c->vsad[0] = me_vsad_approx16;
        }
    }
#endif
}
