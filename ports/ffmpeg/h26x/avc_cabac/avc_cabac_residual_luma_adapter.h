/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_cabac_residual_luma.h"

typedef struct FFViveAVCLuma {
    const H264Context *h;
    H264SliceContext *sl;
    const uint8_t *scan4, *scan8x8;
    int shift;
} FFViveAVCLuma;

bool ff_vive_avc_luma_clear_dc(uint64_t job, uint64_t plane)
{
    FFViveAVCLuma *j = (void *)(uintptr_t)job;
    memset(j->sl->mb_luma_dc[plane], 0, sizeof(j->sl->mb_luma_dc[plane]));
    return true;
}

bool ff_vive_avc_luma_clear_cache(uint64_t job, uint64_t block, uint64_t side)
{
    FFViveAVCLuma *j = (void *)(uintptr_t)job;
    fill_rectangle(&j->sl->non_zero_count_cache[scan8[block]], side, side, 8, 0, 1);
    return true;
}

bool ff_vive_avc_luma_dc(uint64_t job, uint64_t plane, uint64_t category, uint64_t block)
{
    FFViveAVCLuma *j = (void *)(uintptr_t)job;
    decode_cabac_residual_dc(j->h, j->sl, j->sl->mb_luma_dc[plane], category,
                             block, j->scan4, 16);
    return true;
}

bool ff_vive_avc_luma_read4(uint64_t job, uint64_t category, uint64_t block,
                            uint64_t bank, uint64_t qp, uint64_t skip)
{
    FFViveAVCLuma *j = (void *)(uintptr_t)job;
    int16_t *dst = j->sl->mb + ((block * 16) << j->shift);
    decode_cabac_residual_nondc(j->h, j->sl, dst, category, block,
                                j->scan4 + skip, j->h->ps.pps->dequant4_coeff[bank][qp], 16 - skip);
    return true;
}

bool ff_vive_avc_luma_read8(uint64_t job, uint64_t category, uint64_t block,
                            uint64_t bank, uint64_t qp)
{
    FFViveAVCLuma *j = (void *)(uintptr_t)job;
    int16_t *dst = j->sl->mb + ((block * 16) << j->shift);
    decode_cabac_residual_nondc(j->h, j->sl, dst, category, block,
                                j->scan8x8, j->h->ps.pps->dequant8_coeff[bank][qp], 64);
    return true;
}

static av_always_inline void decode_cabac_luma_residual(const H264Context *h,
        H264SliceContext *sl, const uint8_t *scan, const uint8_t *scan8x8,
        int pixel_shift, int mb_type, int cbp, int p)
{
    FFViveAVCLuma job = { h, sl, scan, scan8x8, pixel_shift };
    av_assert0(vive_avc_cabac_luma_residual((uintptr_t)&job, p, !!IS_INTRA16x16(mb_type),
               !!IS_INTRA(mb_type), !!IS_8x8DCT(mb_type), (unsigned)cbp,
               sl->qscale, sl->chroma_qp[0], sl->chroma_qp[1]));
}
