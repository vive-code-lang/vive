/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavcodec/defs.h"
#ifdef VIVE_HEVC_INTRA_UNITS_LOCAL
#include VIVE_HEVC_INTRA_UNITS_LOCAL
#else
#include "hevc_intra_units.h"
#endif

static void ff_vive_hevc_pu(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                            const HEVCSPS *sps, int x, int y, int log_cb)
{
    CABACContext *cc = &lc->cc;
    PredictionUnit *pu = &lc->pu;
    const ptrdiff_t left = cc->bytestream_end - cc->bytestream;
    const size_t cells = (size_t)sps->min_pu_width * sps->min_pu_height;
    MvField *mv = lc->parent->cur_frame->tab_mvf;
    uint64_t low, range, used, mpm, rem;
    av_assert0(vive_hevc_pu_modes(cc->bytestream, left + AV_INPUT_BUFFER_PADDING_SIZE,
        lc->cabac_state, sizeof(lc->cabac_state), layer->tab_ipm, cells,
        (uint8_t *)mv, cells * sizeof(*mv), pu->intra_pred_mode, sizeof(pu->intra_pred_mode),
        pu->intra_pred_mode_c, sizeof(pu->intra_pred_mode_c), pu->chroma_mode_c, sizeof(pu->chroma_mode_c),
        (unsigned)cc->low, cc->range, FFMAX(left,0), UNCHECKED_BITSTREAM_READER, x, y, log_cb,
        sps->log2_ctb_size, sps->log2_min_pu_size, sps->min_pu_width, sizeof(*mv),
        offsetof(MvField,pred_flag), lc->ctb_left_flag, lc->cu.part_mode == PART_NxN,
        sps->chroma_format_idc, pu->mpm_idx, pu->rem_intra_luma_pred_mode,
        &low, &range, &used, &mpm, &rem));
    cc->low = low;
    cc->range = range;
    cc->bytestream += used;
    pu->mpm_idx = mpm;
    pu->rem_intra_luma_pred_mode = rem;
}

static void ff_vive_hevc_default_pu(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                                    const HEVCSPS *sps, int x, int y, int log_cb)
{
    const size_t cells = (size_t)sps->min_pu_width * sps->min_pu_height;
    const int intra = lc->cu.pred_mode == MODE_INTRA;
    MvField *mv = lc->parent->cur_frame->tab_mvf;
    av_assert0(vive_hevc_pu_default(layer->tab_ipm, cells, (uint8_t*)mv,
        intra ? cells*sizeof(*mv) : 0, x, y, log_cb, sps->log2_min_pu_size,
        sps->min_pu_width, sizeof(*mv), offsetof(MvField,pred_flag), intra));
}
