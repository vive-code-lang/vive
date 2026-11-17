/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "avc_cabac_intra_prediction.h"
#include "avc_cabac_input.h"
#include "avc_intra_diagnostics.h"

typedef struct FFViveIntraPrediction {
    const H264Context *h;
    H264SliceContext *sl;
    const uint8_t *start;
} FFViveIntraPrediction;

static inline FFViveIntraPrediction *avci_job(uint64_t job)
{
    return (FFViveIntraPrediction *)(uintptr_t)job;
}

bool ff_vive_avci_cursor(uint64_t job, uint64_t pos, uint64_t low, uint64_t range)
{
    FFViveIntraPrediction *j = avci_job(job);
    j->sl->cabac.low = low;
    j->sl->cabac.range = range;
    j->sl->cabac.bytestream = j->start + pos;
    return true;
}

bool ff_vive_avci_trace_predict(uint64_t job, uint64_t a, uint64_t b, uint64_t minimum)
{
    ff_vive_avc_intra_trace(avci_job(job)->h->avctx, a, b, minimum);
    return true;
}

bool ff_vive_avci_trace_mode(uint64_t job, uint64_t predicted, uint64_t actual)
{
    ff_tlog(avci_job(job)->h->avctx, "i4x4 pred=%d mode=%d\n", (int)predicted, (int)actual);
    return true;
}

bool ff_vive_avci_neighbours(uint64_t job, uint64_t *left, uint64_t *top)
{
    FFViveIntraPrediction *j = avci_job(job);
    H264SliceContext *sl = j->sl;
    *left = sl->left_type[LTOP] ? j->h->chroma_pred_mode_table[sl->left_mb_xy[LTOP]] : 0;
    *top = sl->top_type ? j->h->chroma_pred_mode_table[sl->top_mb_xy] : 0;
    return true;
}

bool ff_vive_avci_raw(uint64_t job, uint64_t mode)
{
    FFViveIntraPrediction *j = avci_job(job);
    j->h->chroma_pred_mode_table[j->sl->mb_xy] = mode;
    return true;
}

bool ff_vive_avci_chroma(uint64_t job, uint64_t mode)
{
    avci_job(job)->sl->chroma_pred_mode = mode;
    return true;
}

bool ff_vive_avci_luma16(uint64_t job, uint64_t mode, uint64_t valid)
{
    avci_job(job)->sl->intra16x16_pred_mode = valid ? (int)mode : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_avci_report(uint64_t job, uint64_t small, uint64_t fault)
{
    ff_vive_avc_intra_fault(avci_job(job)->h->avctx, small, fault);
    return true;
}

static int ff_vive_avc_intra_prediction(const H264Context *h, H264SliceContext *sl,
                                        int *mb_type, int dct8x8_allowed, int decode_chroma)
{
    FFCabacView input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac);
    FFViveIntraPrediction job = { h, sl, sl->cabac.bytestream };
    uint8_t *history = IS_INTRA4x4(*mb_type) ?
        (uint8_t *)sl->intra4x4_pred_mode + h->mb2br_xy[sl->mb_xy] : NULL;
    uint64_t selected, refused;
#ifdef TRACE
    const unsigned trace = 1;
#else
    const unsigned trace = 0;
#endif
    if (!vive_avc_cabac_intra_prediction(input.data, input.size, sl->cabac_state,
                                         sizeof(sl->cabac_state),
                                         (uint8_t *)sl->intra4x4_pred_mode_cache,
                                         sizeof(sl->intra4x4_pred_mode_cache), history,
                                         history ? 7 : 0, (uintptr_t)&job,
                                         (uint32_t)sl->cabac.low, sl->cabac.range, input.end,
                                         ff_vive_cabac_read_mode(), *mb_type, dct8x8_allowed,
                                         decode_chroma, sl->top_samples_available,
                                         sl->left_samples_available, sl->neighbor_transform_size,
                                         (int64_t)sl->intra16x16_pred_mode, trace, &selected, &refused))
        return -1;
    *mb_type = selected;
    return refused ? -1 : 0;
}
