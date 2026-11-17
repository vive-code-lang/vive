/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avc_mb.h>

typedef struct AvcLuma {
    const H264Context *h;
    H264SliceContext *sl;
    const int *offset;
    uint8_t *dest;
    int stride, plane, shift;
} AvcLuma;

static AvcLuma *luma_call(uint64_t ptr) { return (AvcLuma *)(uintptr_t)ptr; }

static int16_t *coefficient_block(AvcLuma *j, int i)
{
    return j->sl->mb + ((j->plane * 256 + i * 16) << j->shift);
}

bool vv_amb_pred8(uint64_t job, uint64_t i, uint64_t mode, uint64_t op, uint64_t left, uint64_t right)
{
    AvcLuma *j = luma_call(job);
    uint8_t *dst = j->dest + j->offset[i];
    if (op == 1)
        j->h->hpc.pred8x8l_add[mode](dst, coefficient_block(j, i), j->stride);
    else if (op == 2)
        j->h->hpc.pred8x8l_filter_add[mode](dst, coefficient_block(j, i), left, right, j->stride);
    else
        j->h->hpc.pred8x8l[mode](dst, left, right, j->stride);
    return true;
}

bool vv_amb_repeat_sample(uint64_t job, uint64_t i, uint64_t *sample)
{
    AvcLuma *j = luma_call(job);
    uint8_t *ptr = j->dest + j->offset[i];
    *sample = j->shift ? ((uint16_t *)ptr)[3 - j->stride / 2] : ptr[3 - j->stride];
    return true;
}

bool vv_amb_pred4(uint64_t job, uint64_t i, uint64_t mode, uint64_t action, uint64_t sample)
{
    AvcLuma *j = luma_call(job);
    uint8_t *dst = j->dest + j->offset[i];
    uint32_t narrow = sample;
    if (action == 3) {
        j->h->hpc.pred4x4_add[mode](dst, coefficient_block(j, i), j->stride);
    } else {
        uint8_t *right = action == 1 ? dst + (4 << j->shift) - j->stride :
                         action == 2 ? (j->shift ? (uint8_t *)&sample : (uint8_t *)&narrow) : NULL;
        j->h->hpc.pred4x4[mode](dst, right, j->stride);
    }
    return true;
}

bool vv_amb_pred16(uint64_t job, uint64_t mode)
{
    AvcLuma *j = luma_call(job);
    j->h->hpc.pred16x16[mode](j->dest, j->stride);
    return true;
}

bool vv_amb_idct(uint64_t job, uint64_t i, uint64_t action)
{
    AvcLuma *j = luma_call(job);
    const H264DSPContext *d = &j->h->h264dsp;
    void (*const add[])(uint8_t *, int16_t *, int) = {
        d->add_pixels4_clear, d->add_pixels8_clear, d->idct_dc_add, d->idct_add,
        d->idct8_dc_add, d->idct8_add
    };
    add[action](j->dest + j->offset[i], coefficient_block(j, i), j->stride);
    return true;
}

bool vv_amb_luma_dc(uint64_t job)
{
    AvcLuma *j = luma_call(job);
    int p = j->plane, qp = p ? j->sl->chroma_qp[p-1] : j->sl->qscale;
    j->h->h264dsp.luma_dc_dequant_idct(coefficient_block(j, 0), j->sl->mb_luma_dc[p],
                                        j->h->ps.pps->dequant4_coeff[p][qp][0]);
    return true;
}

bool vv_amb_idct_plane(uint64_t job, uint64_t action)
{
    AvcLuma *j = luma_call(job);
    int16_t *mb = coefficient_block(j, 0);
    uint8_t *nnz = j->sl->non_zero_count_cache + j->plane * 40;
    switch (action) {
    case 0: j->h->hpc.pred16x16_add[j->sl->intra16x16_pred_mode](j->dest, j->offset, mb, j->stride); break;
    case 1: j->h->h264dsp.idct_add16intra(j->dest, j->offset, mb, j->stride, nnz); break;
    case 2: j->h->h264dsp.idct8_add4(j->dest, j->offset, mb, j->stride, nnz); break;
    case 3: j->h->h264dsp.idct_add16(j->dest, j->offset, mb, j->stride, nnz); break;
    }
    return true;
}

static av_always_inline void hl_decode_mb_predict_luma(const H264Context *h, H264SliceContext *sl,
                                                       int kind, int simple, int bypass, int shift,
                                                       const int *offset, int stride, uint8_t *dest, int p)
{
    AvcLuma j = {h, sl, offset + p*16, dest, stride, p, shift};
    vive_avc_mb_predict((uintptr_t)&j, (uint8_t *)sl->mb, sizeof(sl->mb),
                        (uint8_t *)sl->mb_luma_dc[p], sizeof(sl->mb_luma_dc[p]),
                        sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                        (uint8_t *)sl->intra4x4_pred_mode_cache, sizeof(sl->intra4x4_pred_mode_cache),
                        p, (uint32_t)kind, bypass, shift, h->ps.sps->profile_idc, (uint32_t)h->x264_build,
                        sl->topleft_samples_available, sl->topright_samples_available, sl->intra16x16_pred_mode);
}

static av_always_inline void hl_decode_mb_idct_luma(const H264Context *h, H264SliceContext *sl,
                                                    int kind, int simple, int bypass, int shift,
                                                    const int *offset, int stride, uint8_t *dest, int p)
{
    AvcLuma j = {h, sl, offset + p*16, dest, stride, p, shift};
    vive_avc_mb_inverse((uintptr_t)&j, (uint8_t *)sl->mb, sizeof(sl->mb),
                        sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache), p, (uint32_t)kind,
                        bypass, shift, h->ps.sps->profile_idc, sl->intra16x16_pred_mode, sl->cbp);
}
