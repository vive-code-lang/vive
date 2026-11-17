/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "hevc_sao_control.h"
#include "pixels_adapter.h"

typedef struct ViveSAOJob {
    HEVCLocalContext *lc;
    const HEVCLayerContext *layer;
    const HEVCContext *decoder;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    SAOParams *sao;
    int component;
    /* Frame, saved horizontal edges, saved vertical edges, scratch. */
    uint8_t *base[4];
} ViveSAOJob;

static inline ViveSAOJob *sao_job(uint64_t handle)
{
    return (ViveSAOJob *)(uintptr_t)handle;
}

bool ff_vive_sao_geometry(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *columns,
                          uint64_t *rows, uint64_t *log2_ctb, uint64_t *chroma, uint64_t *shift,
                          uint64_t *max_pb, uint64_t *padding)
{
    const HEVCSPS *s = sao_job(handle)->sps;
    *w = s->width;
    *h = s->height;
    *columns = s->ctb_width;
    *rows = s->ctb_height;
    *log2_ctb = s->log2_ctb_size;
    *chroma = s->chroma_format_idc;
    *shift = s->pixel_shift;
    *max_pb = MAX_PB_SIZE;
    *padding = AV_INPUT_BUFFER_PADDING_SIZE;
    return true;
}

bool ff_vive_sao_restrictions(uint64_t handle, uint64_t rs, uint64_t *cross, uint64_t *tiles,
                              uint64_t *cross_tile, uint64_t *bypass, uint64_t *pcm, uint64_t *unfiltered)
{
    ViveSAOJob *job = sao_job(handle);
    *cross = job->layer->filter_slice_edges[rs];
    *tiles = job->pps->tiles_enabled_flag;
    *cross_tile = job->pps->loop_filter_across_tiles_enabled_flag;
    *bypass = job->pps->transquant_bypass_enable_flag;
    *pcm = job->sps->pcm_enabled;
    *unfiltered = job->sps->pcm_loop_filter_disabled;
    return true;
}

bool ff_vive_sao_slice_address(uint64_t handle, uint64_t rs, uint64_t *value)
{
    *value = sao_job(handle)->layer->tab_slice_address[rs];
    return true;
}

bool ff_vive_sao_tile_id(uint64_t handle, uint64_t rs, uint64_t *value)
{
    const HEVCPPS *pps = sao_job(handle)->pps;
    *value = pps->tile_id[pps->ctb_addr_rs_to_ts[rs]];
    return true;
}

bool ff_vive_sao_plane(uint64_t handle, uint64_t rs, uint64_t channel,
                       uint64_t *kind, uint64_t *hx, uint64_t *vy, uint64_t *pitch)
{
    ViveSAOJob *job = sao_job(handle);
    const AVFrame *frame = job->decoder->cur_frame->f;
    job->component = channel;
    job->sao = &job->layer->sao[rs];
    job->base[0] = frame->data[channel];
    job->base[1] = job->layer->sao_pixel_buffer_h[channel];
    job->base[2] = job->layer->sao_pixel_buffer_v[channel];
    job->base[3] = job->lc->edge_emu_buffer;
    *kind = job->sao->type_idx[channel];
    *hx = job->sps->hshift[channel];
    *vy = job->sps->vshift[channel];
    *pitch = frame->linesize[channel];
    return true;
}

bool ff_vive_sao_applied(uint64_t handle, uint64_t rs, uint64_t *applied)
{
    ViveSAOJob *job = sao_job(handle);
    *applied = job->layer->sao[rs].type_idx[job->component] == SAO_APPLIED;
    return true;
}

bool ff_vive_sao_mark_applied(uint64_t handle)
{
    ViveSAOJob *job = sao_job(handle);
    job->sao->type_idx[job->component] = SAO_APPLIED;
    return true;
}

bool ff_vive_sao_copy_span(uint64_t handle, uint64_t dst, uint64_t kind, uint64_t src, uint64_t size)
{
    ViveSAOJob *job = sao_job(handle);
    vive_sao_copy_exact(job->base[3] + (ptrdiff_t)dst, job->base[kind] + (ptrdiff_t)src, size);
    return true;
}

bool ff_vive_sao_copy_column(uint64_t handle, uint64_t dst, uint64_t pitch, uint64_t src,
                             uint64_t unit, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    copy_vert(job->base[3] + (ptrdiff_t)dst, job->base[2] + (ptrdiff_t)src,
              job->sps->pixel_shift, h, (ptrdiff_t)pitch, unit);
    return true;
}

bool ff_vive_sao_copy_frame(uint64_t handle, uint64_t dst, uint64_t ds, uint64_t src,
                            uint64_t ss, uint64_t width, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    copy_CTB(job->base[3] + (ptrdiff_t)dst, job->base[0] + (ptrdiff_t)src,
             width, h, (ptrdiff_t)ds, (ptrdiff_t)ss);
    return true;
}

bool ff_vive_sao_save_edges(uint64_t handle, uint64_t at, uint64_t stride, uint64_t x,
                            uint64_t y, uint64_t w, uint64_t h, uint64_t cx, uint64_t cy)
{
    ViveSAOJob *job = sao_job(handle);
    copy_CTB_to_hv(job->layer, job->sps, job->base[0] + (ptrdiff_t)at, (ptrdiff_t)stride,
                   x, y, w, h, job->component, cx, cy);
    return true;
}

bool ff_vive_sao_restore_pcm(uint64_t handle, uint64_t at, uint64_t stride, uint64_t scratch,
                             uint64_t pitch, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    restore_tqb_pixels(job->layer, job->pps, job->sps, job->base[0] + (ptrdiff_t)at,
                       job->base[3] + (ptrdiff_t)scratch, (ptrdiff_t)stride, (ptrdiff_t)pitch,
                       x, y, w, h, job->component);
    return true;
}

bool ff_vive_sao_band_dispatch(uint64_t handle, uint64_t slot, uint64_t at, uint64_t stride,
                               uint64_t kind, uint64_t input, uint64_t pitch, uint64_t w, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    int c = job->component;
    job->decoder->hevcdsp.sao_band_filter[slot](job->base[0] + (ptrdiff_t)at,
        job->base[kind] + (ptrdiff_t)input, (ptrdiff_t)stride, (ptrdiff_t)pitch,
        job->sao->offset_val[c], job->sao->band_position[c], w, h);
    return true;
}

bool ff_vive_sao_edge_dispatch(uint64_t handle, uint64_t slot, uint64_t at, uint64_t stride,
                               uint64_t scratch, uint64_t w, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    int c = job->component;
    job->decoder->hevcdsp.sao_edge_filter[slot](job->base[0] + (ptrdiff_t)at,
        job->base[3] + (ptrdiff_t)scratch, (ptrdiff_t)stride, job->sao->offset_val[c],
        job->sao->eo_class[c], w, h);
    return true;
}

bool ff_vive_sao_restore_dispatch(uint64_t handle, uint64_t mode, uint64_t flags,
                                  uint64_t at, uint64_t stride, uint64_t scratch,
                                  uint64_t pitch, uint64_t w, uint64_t h)
{
    ViveSAOJob *job = sao_job(handle);
    int borders[4];
    uint8_t vertical[2], horizontal[2], diagonal[4];
    for (int i = 0; i < 4; i++) {
        borders[i] = flags >> i & 1;
        diagonal[i] = flags >> (8 + i) & 1;
    }
    for (int i = 0; i < 2; i++) {
        vertical[i] = flags >> (4 + i) & 1;
        horizontal[i] = flags >> (6 + i) & 1;
    }
    job->decoder->hevcdsp.sao_edge_restore[mode](job->base[0] + (ptrdiff_t)at,
        job->base[3] + (ptrdiff_t)scratch, (ptrdiff_t)stride, (ptrdiff_t)pitch, job->sao,
        borders, w, h, job->component, vertical, horizontal, diagonal);
    return true;
}

static void sao_filter_CTB(HEVCLocalContext *lc, const HEVCLayerContext *l,
                           const HEVCContext *s, const HEVCPPS *pps, const HEVCSPS *sps,
                           int x, int y)
{
    ViveSAOJob job = {.lc = lc, .layer = l, .decoder = s, .pps = pps, .sps = sps};
    av_assert0(vive_hevc_sao_ctb((uintptr_t)&job, x, y));
}
