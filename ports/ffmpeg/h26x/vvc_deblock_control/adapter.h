/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_deblock_control.h"

typedef struct VVCFilterEdge {
    int32_t beta[4], tc[4];
    uint8_t no_p[4], no_q[4], max_p[4], max_q[4];
} VVCFilterEdge;

_Static_assert(sizeof(VVCFilterEdge) == 48 && offsetof(VVCFilterEdge, tc) == 16 &&
               offsetof(VVCFilterEdge, no_p) == 32 && offsetof(VVCFilterEdge, no_q) == 36 &&
               offsetof(VVCFilterEdge, max_p) == 40 && offsetof(VVCFilterEdge, max_q) == 44,
               "H.266 four-lane deblocking parameters");

typedef struct VVCDeblockJob {
    const VVCFrameContext *fc;
    const DBParams *params;
    int direction, component;
} VVCDeblockJob;

static uint8_t *vvd_pixel(const VVCDeblockJob *job, int x, int y)
{
    const VVCSPS *sps = job->fc->ps.sps;
    const AVFrame *frame = job->fc->frame;
    const int c = job->component;
    return frame->data[c] + (ptrdiff_t)(y >> sps->vshift[c]) * frame->linesize[c]
                          + ((ptrdiff_t)(x >> sps->hshift[c]) << sps->pixel_shift);
}

bool ff_vive_vvd_ladf(uint64_t handle, uint64_t x, uint64_t y, uint64_t *level)
{
    const VVCDeblockJob *job = (const VVCDeblockJob *)(uintptr_t)handle;
    *level = job->fc->vvcdsp.lf.ladf_level[job->direction](vvd_pixel(job, x, y), job->fc->frame->linesize[0]);
    return true;
}

bool ff_vive_vvd_filter(uint64_t handle, uint64_t x, uint64_t y, uint64_t argument,
                        uint8_t *bytes, size_t length)
{
    const VVCDeblockJob *job = (const VVCDeblockJob *)(uintptr_t)handle;
    const VVCFrameContext *fc = job->fc;
    const VVCFilterEdge *edge = (const VVCFilterEdge *)bytes;
    __typeof__(fc->vvcdsp.lf.filter_luma[0]) filter = job->component ? fc->vvcdsp.lf.filter_chroma[job->direction]
                                                                    : fc->vvcdsp.lf.filter_luma[job->direction];
    filter(vvd_pixel(job, x, y), fc->frame->linesize[job->component], edge->beta, edge->tc, edge->no_p,
           edge->no_q, edge->max_p, edge->max_q, argument);
    return true;
}

bool ff_vive_vvd_component(uint64_t handle, uint64_t c, uint64_t across0, uint64_t along0,
                           uint64_t across_end, uint64_t along_end)
{
    VVCDeblockJob *job = (VVCDeblockJob *)(uintptr_t)handle;
    const VVCFrameContext *fc = job->fc;
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const H266RawSPS *raw = sps->r;
    const int vertical = job->direction;
    const size_t cb_cells = (size_t)pps->min_cb_width * pps->min_cb_height;
    const size_t tu_cells = (size_t)pps->min_tu_width * pps->min_tu_height;
    const uint8_t *sizes = vertical ? fc->tab.tb_width[CHROMA] : fc->tab.tb_height[CHROMA];
    const uint8_t *modes = fc->tab.cpm[!!c];
    VVCFilterEdge edge = {0};
    job->component = c;
    return vive_vvc_deblock_plane((uint8_t *)&edge, sizeof(edge), fc->tab.bs[vertical][c], tu_cells,
                  (const uint8_t *)fc->tab.qp[c], c ? tu_cells : cb_cells,
                  fc->tab.max_len_p[vertical], c ? 0 : tu_cells, fc->tab.max_len_q[vertical], c ? 0 : tu_cells,
                  sizes, c ? tu_cells : 0, modes, raw->sps_palette_enabled_flag ? cb_cells : 0,
                  (const uint8_t *)sps->ladf_interval_lower_bound, sizeof(sps->ladf_interval_lower_bound),
                  (const uint8_t *)raw->sps_ladf_qp_offset, sizeof(raw->sps_ladf_qp_offset),
                  handle, c, vertical, across0, along0, across_end, along_end, sps->ctb_size_y,
                  vertical ? sps->hshift[c] : sps->vshift[c], vertical ? sps->vshift[c] : sps->hshift[c],
                  c ? MIN_TU_LOG2 : sps->min_cb_log2_size_y, c ? pps->min_tu_width : pps->min_cb_width,
                  sps->min_cb_log2_size_y, pps->min_cb_width, pps->min_tu_width, c ? sps->qp_bd_offset : 0,
                  job->params->tc_offset[c], job->params->beta_offset[c], raw->sps_palette_enabled_flag,
                  raw->sps_ladf_enabled_flag, raw->sps_ladf_lowest_interval_qp_offset, sps->num_ladf_intervals,
                  HAVE_BIGENDIAN);
}

static void vvd_filter_ctu(const VVCLocalContext *lc, int x, int y, int rs, int direction)
{
    const VVCFrameContext *fc = lc->fc;
    VVCDeblockJob job = {fc, fc->tab.deblock + rs, direction, 0};
    av_assert0(vive_vvc_deblock_ctu((uintptr_t)&job, x, y, fc->ps.pps->width, fc->ps.pps->height,
                                   fc->ps.sps->ctb_size_y, direction, fc->ps.sps->r->sps_chroma_format_idc));
}

void ff_vvc_deblock_vertical(const VVCLocalContext *lc, const int x, const int y, const int rs)
{
    vvd_filter_ctu(lc, x, y, rs, 1);
}
void ff_vvc_deblock_horizontal(const VVCLocalContext *lc, const int x, const int y, const int rs)
{
    vvd_filter_ctu(lc, x, y, rs, 0);
}
