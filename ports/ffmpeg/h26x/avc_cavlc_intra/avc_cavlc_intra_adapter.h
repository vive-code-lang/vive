/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_cavlc_intra.h"
#include "bit_context.h"
#include "avc_intra_diagnostics.h"

typedef struct FFViveCAVLCIntra {
    const H264Context *h;
    H264SliceContext *sl;
} FFViveCAVLCIntra;

static inline FFViveCAVLCIntra *avcl_intra(uint64_t job)
{
    return (FFViveCAVLCIntra *)(uintptr_t)job;
}

bool ff_vive_avcl_intra_bits(uint64_t job, uint64_t pos)
{
    ff_vive_h26x_at(&avcl_intra(job)->sl->gb, pos);
    return true;
}

bool ff_vive_avcl_intra_trace(uint64_t job, uint64_t left, uint64_t top, uint64_t minimum)
{
    ff_vive_avc_intra_trace(avcl_intra(job)->h->avctx, left, top, minimum);
    return true;
}

bool ff_vive_avcl_intra_report(uint64_t job, uint64_t small, uint64_t fault)
{
    ff_vive_avc_intra_fault(avcl_intra(job)->h->avctx, small, fault);
    return true;
}

bool ff_vive_avcl_intra_luma16(uint64_t job, uint64_t mode, uint64_t valid)
{
    avcl_intra(job)->sl->intra16x16_pred_mode = valid ? (int)mode : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_avcl_intra_chroma(uint64_t job, uint64_t mode)
{
    avcl_intra(job)->sl->chroma_pred_mode = mode;
    return true;
}

static int ff_vive_cavlc_intra(const H264Context *h, H264SliceContext *sl, unsigned *mb_type,
                               int dct8x8_allowed)
{
    FFViveCAVLCIntra job = { h, sl };
    FFViveH26xBits reader = ff_vive_h26x_bits(&sl->gb);
    uint8_t *history = IS_INTRA4x4(*mb_type) ?
        (uint8_t *)sl->intra4x4_pred_mode + h->mb2br_xy[sl->mb_xy] : NULL;
    int chroma = h->ps.sps->chroma_format_idc == 1 || h->ps.sps->chroma_format_idc == 2;
    uint64_t selected, refused;
#ifdef TRACE
    const unsigned trace = 1;
#else
    const unsigned trace = 0;
#endif
    if (!vive_avc_cavlc_intra(reader.data, reader.bytes, (uint8_t *)sl->intra4x4_pred_mode_cache,
                              sizeof(sl->intra4x4_pred_mode_cache), history, history ? 7 : 0,
                              (uintptr_t)&job, reader.pos, reader.limit, *mb_type, dct8x8_allowed,
                              chroma, sl->top_samples_available, sl->left_samples_available,
                              (int64_t)sl->intra16x16_pred_mode, trace, &selected, &refused))
        return -1;
    *mb_type = selected;
    return refused ? -1 : 0;
}
