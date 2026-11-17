/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "hevc_deblock_control.h"

typedef struct HEVCDeblockJob {
    const HEVCContext *decoder;
    const HEVCLayerContext *layer;
    const HEVCPPS *pps;
} HEVCDeblockJob;

static const HEVCDeblockJob *hevc_deblock_job(uint64_t job)
{
    return (const HEVCDeblockJob *)(uintptr_t)job;
}

/* Matches pic_arrays_init's backing allocation, including its extra row/column. */
static size_t ff_vive_hevc_qp_extent(const HEVCSPS *sps)
{
    return (size_t)((sps->width >> sps->log2_min_cb_size) + 1) *
                   ((sps->height >> sps->log2_min_cb_size) + 1);
}

void ff_hevc_set_qPy(HEVCLocalContext *lc, const HEVCLayerContext *l, const HEVCPPS *pps,
                     int xBase, int yBase, int log2_cb_size)
{
    const HEVCSPS *sps = pps->sps;
    uint64_t first, qp;
    av_assert0(vive_hevc_predict_qp((const uint8_t *)l->qp_y_tab, ff_vive_hevc_qp_extent(sps),
               xBase, yBase, sps->log2_ctb_size, pps->diff_cu_qp_delta_depth, sps->log2_min_cb_size,
               sps->min_cb_width, lc->first_qp_group, lc->tu.is_cu_qp_delta_coded,
               lc->parent->sh.slice_qp, lc->qPy_pred, lc->tu.cu_qp_delta, sps->qp_bd_offset,
               &first, &qp));
    lc->first_qp_group = first;
    lc->qp_y = (int)qp;
}

bool ff_vive_hdb_frame(uint64_t ref, uint64_t *width, uint64_t *height, uint64_t *log_ctb,
                       uint64_t *ctb_stride, uint64_t *bs_stride, uint64_t *format,
                       uint64_t *pcm_enabled, uint64_t *pcm_disabled, uint64_t *bypass)
{
    const HEVCDeblockJob *j = hevc_deblock_job(ref);
    const HEVCSPS *sps = j->pps->sps;
    *width = sps->width; *height = sps->height; *log_ctb = sps->log2_ctb_size;
    *ctb_stride = sps->ctb_width; *bs_stride = j->layer->bs_width;
    *format = sps->chroma_format_idc; *pcm_enabled = sps->pcm_enabled;
    *pcm_disabled = sps->pcm_loop_filter_disabled; *bypass = j->pps->transquant_bypass_enable_flag;
    return true;
}

bool ff_vive_hdb_maps(uint64_t ref, uint64_t *log_cb, uint64_t *cb_stride, uint64_t *log_pu,
                      uint64_t *pu_width, uint64_t *pu_height)
{
    const HEVCSPS *sps = hevc_deblock_job(ref)->pps->sps;
    *log_cb = sps->log2_min_cb_size; *cb_stride = sps->min_cb_width;
    *log_pu = sps->log2_min_pu_size; *pu_width = sps->min_pu_width; *pu_height = sps->min_pu_height;
    return true;
}

bool ff_vive_hdb_offsets(uint64_t ref, uint64_t index, uint64_t *tc, uint64_t *beta)
{
    const DBParams *p = &hevc_deblock_job(ref)->layer->deblock[index];
    *tc = p->tc_offset;
    *beta = p->beta_offset;
    return true;
}

bool ff_vive_hdb_chroma(uint64_t ref, uint64_t plane, uint64_t *hs, uint64_t *vs, uint64_t *offset)
{
    const HEVCPPS *pps = hevc_deblock_job(ref)->pps;
    *hs = pps->sps->hshift[plane];
    *vs = pps->sps->vshift[plane];
    *offset = plane == 1 ? pps->cb_qp_offset : pps->cr_qp_offset;
    return true;
}

bool ff_vive_hdb_filter(uint64_t ref, uint64_t plane, uint64_t horizontal, uint64_t masked,
                        uint64_t x, uint64_t y, uint64_t beta, uint64_t tc0, uint64_t tc1,
                        uint64_t masks_p, uint64_t masks_q)
{
    const HEVCDeblockJob *job = hevc_deblock_job(ref);
    const HEVCDSPContext *dsp = &job->decoder->hevcdsp;
    const AVFrame *f = job->decoder->cur_frame->f;
    ptrdiff_t stride = f->linesize[plane];
    uint8_t *src = f->data[plane] + (ptrdiff_t)y * stride + ((size_t)x << job->pps->sps->pixel_shift);
    const uint8_t p[2] = { masks_p, masks_p >> 8 }, q[2] = { masks_q, masks_q >> 8 };
    const int32_t tc[2] = { tc0, tc1 };
    if (plane == 0) {
        void (*fn)(uint8_t *, ptrdiff_t, int, const int32_t *, const uint8_t *, const uint8_t *);
        if (masked)
            fn = horizontal ? dsp->hevc_h_loop_filter_luma_c : dsp->hevc_v_loop_filter_luma_c;
        else
            fn = horizontal ? dsp->hevc_h_loop_filter_luma : dsp->hevc_v_loop_filter_luma;
        fn(src, stride, beta, tc, p, q);
    } else {
        void (*fn)(uint8_t *, ptrdiff_t, const int32_t *, const uint8_t *, const uint8_t *);
        if (masked)
            fn = horizontal ? dsp->hevc_h_loop_filter_chroma_c : dsp->hevc_v_loop_filter_chroma_c;
        else
            fn = horizontal ? dsp->hevc_h_loop_filter_chroma : dsp->hevc_v_loop_filter_chroma;
        fn(src, stride, tc, p, q);
    }
    return true;
}

static void deblocking_filter_CTB(const HEVCContext *s, const HEVCLayerContext *l,
                                  const HEVCPPS *pps, const HEVCSPS *sps, int x, int y)
{
    const HEVCDeblockJob job = { s, l, pps };
    const size_t bs = (size_t)l->bs_width * l->bs_height;
    const size_t pcm = (size_t)(sps->min_pu_width + 1) * (sps->min_pu_height + 1);
    av_assert0(vive_hevc_deblock_ctb(l->horizontal_bs, bs, l->vertical_bs, bs,
               (const uint8_t *)l->qp_y_tab, ff_vive_hevc_qp_extent(sps), l->is_pcm, pcm,
               (uintptr_t)&job, x, y));
}
