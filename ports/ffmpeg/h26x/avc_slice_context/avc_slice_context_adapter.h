/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_SLICE_CONTEXT_LOCAL
#include VIVE_AVC_SLICE_CONTEXT_LOCAL
#else
#include <vive_avc_slice_context.h>
#endif
#include <avc_slice_formats_adapter.h>

static void init_scan_tables(H264Context *h);
static enum AVPixelFormat get_pixel_format(H264Context *h, int force);

typedef struct AvcDecoderContext {
    H264Context *h;
    const H264SliceContext *sl;
} AvcDecoderContext;

static AvcDecoderContext *avc_context(uint64_t ctx)
{
    return (AvcDecoderContext *)(uintptr_t)ctx;
}

bool vvactx_aspect(uint64_t ctx)
{
    H264Context *h = avc_context(ctx)->h;
    ff_set_sar(h->avctx, h->ps.sps->vui.sar);
    av_pix_fmt_get_chroma_sub_sample(h->avctx->pix_fmt, &h->chroma_x_shift, &h->chroma_y_shift);
    return true;
}

bool vvactx_header_inputs(uint64_t ctx, uint64_t *depth, uint64_t *chroma, uint64_t *timing,
                          uint64_t *tick, uint64_t *scale, uint64_t *build, uint64_t *threaded,
                          uint64_t *count, uint64_t *stride)
{
    H264Context *h = avc_context(ctx)->h;
    const SPS *s = h->ps.sps;
    *depth = s->bit_depth_luma;
    *chroma = s->chroma_format_idc;
    *timing = s->timing_info_present_flag;
    *tick = s->num_units_in_tick;
    *scale = s->time_scale;
    *build = (uint32_t)h->x264_build;
    *threaded = HAVE_THREADS && (h->avctx->active_thread_type & FF_THREAD_SLICE);
    *count = h->nb_slice_ctx;
    *stride = h->mb_stride;
    return true;
}

bool vvactx_frame_rate(uint64_t ctx, uint64_t period, uint64_t scale)
{
    AVRational *rate = &avc_context(ctx)->h->avctx->framerate;
    av_reduce(&rate->den, &rate->num, period, scale, 1 << 30);
    return true;
}

bool vvactx_release_tables(uint64_t ctx)
{
    ff_h264_free_tables(avc_context(ctx)->h);
    return true;
}

bool vvactx_interlace(uint64_t ctx, uint64_t first, uint64_t prev)
{
    H264Context *h = avc_context(ctx)->h;
    h->first_field = first;
    h->prev_interlaced_frame = prev;
    return true;
}

bool vvactx_scans(uint64_t ctx)
{
    init_scan_tables(avc_context(ctx)->h);
    return true;
}

bool vvactx_alloc_tables(uint64_t ctx, uint64_t *status)
{
    *status = ff_h264_alloc_tables(avc_context(ctx)->h);
    return true;
}

bool vvactx_codec_state(uint64_t ctx, uint64_t depth, uint64_t high, uint64_t chroma)
{
    H264Context *h = avc_context(ctx)->h;
    h->cur_bit_depth_luma = h->avctx->bits_per_raw_sample = h->bit_depth_luma = depth;
    h->cur_chroma_format_idc = h->chroma_format_idc = chroma;
    h->pixel_shift = high;
    return true;
}

bool vvactx_dsp(uint64_t ctx, uint64_t depth, uint64_t chroma)
{
    H264Context *h = avc_context(ctx)->h;
    ff_h264dsp_init(&h->h264dsp, depth, chroma);
    ff_h264chroma_init(&h->h264chroma, h->ps.sps->bit_depth_chroma);
#if CONFIG_LIBVIVE_H264_MC_CHROMA && !HAVE_BIGENDIAN
    vive_h264_mc_chroma_init(&h->h264chroma, h->ps.sps->bit_depth_chroma);
#endif
    ff_h264qpel_init(&h->h264qpel, depth);
    ff_h264_pred_init(&h->hpc, AV_CODEC_ID_H264, depth, chroma);
    ff_videodsp_init(&h->vdsp, depth);
    return true;
}

bool vvactx_bind_slice(uint64_t ctx, uint64_t i, uint64_t offset)
{
    H264Context *h = avc_context(ctx)->h;
    H264SliceContext *sl = &h->slice_ctx[i];
    sl->h264 = h;
    sl->intra4x4_pred_mode = h->intra4x4_pred_mode + offset;
    sl->mvd_table[0] = h->mvd_table[0] + offset;
    sl->mvd_table[1] = h->mvd_table[1] + offset;
    return true;
}

bool vvactx_init_slice(uint64_t ctx, uint64_t i)
{
    H264Context *h = avc_context(ctx)->h;
    ff_h264_slice_context_init(h, &h->slice_ctx[i]);
    return true;
}

bool vvactx_initialized(uint64_t ctx, uint64_t state)
{
    avc_context(ctx)->h->context_initialized = state;
    return true;
}

bool vvactx_diagnostic(uint64_t ctx, uint64_t event)
{
    H264Context *h = avc_context(ctx)->h;
    switch (event) {
    case 0: av_log(h->avctx, AV_LOG_ERROR, "Could not allocate memory\n"); break;
    case 1: av_log(h->avctx, AV_LOG_ERROR, "Unsupported bit depth %d\n", h->ps.sps->bit_depth_luma); break;
    case 2: av_log(h->avctx, AV_LOG_ERROR, "changing width %d -> %d / height %d -> %d on slice %d\n",
                   h->width, h->avctx->coded_width, h->height, h->avctx->coded_height,
                   h->current_slice + 1); break;
    case 3: av_log(h->avctx, AV_LOG_ERROR, "h264_slice_header_init() failed\n"); break;
    }
    return true;
}

bool vvactx_replace_pps(uint64_t ctx)
{
    const AvcDecoderContext *j = avc_context(ctx);
    av_refstruct_replace(&j->h->ps.pps, j->h->ps.pps_list[j->sl->pps_id]);
    return true;
}

bool vvactx_activate_sps(uint64_t ctx, uint64_t *changed)
{
    H264ParamSets *ps = &avc_context(ctx)->h->ps;
    *changed = ps->sps != ps->pps->sps;
    if (*changed)
        ps->sps = ps->pps->sps;
    return true;
}

bool vvactx_sequence(uint64_t ctx, uint64_t *w, uint64_t *h, uint64_t *depth, uint64_t *chroma)
{
    const SPS *s = avc_context(ctx)->h->ps.sps;
    *w = s->mb_width;
    *h = s->mb_height;
    *depth = s->bit_depth_luma;
    *chroma = s->chroma_format_idc;
    return true;
}

bool vvactx_active(uint64_t ctx, uint64_t *w, uint64_t *h, uint64_t *depth, uint64_t *chroma,
                   uint64_t *dispatch_depth, uint64_t *dispatch_chroma)
{
    H264Context *c = avc_context(ctx)->h;
    *w = c->mb_width;
    *h = c->mb_height;
    *depth = c->cur_bit_depth_luma;
    *chroma = c->cur_chroma_format_idc;
    *dispatch_depth = c->bit_depth_luma;
    *dispatch_chroma = c->chroma_format_idc;
    return true;
}

bool vvactx_public_state(uint64_t ctx, uint64_t *w, uint64_t *height, uint64_t *native, uint64_t *role,
                         uint64_t *init, uint64_t *finished, uint64_t *primary)
{
    const AvcDecoderContext *j = avc_context(ctx);
    const H264Context *h = j->h;
    *w = h->avctx->coded_width;
    *height = h->avctx->coded_height;
    *native = (int)h->avctx->pix_fmt;
    *role = avc_format_id(h->avctx->pix_fmt);
    *init = h->context_initialized;
    *finished = h->setup_finished;
    *primary = j->sl == h->slice_ctx;
    return true;
}

bool vvactx_choose_format(uint64_t ctx, uint64_t force, uint64_t *native, uint64_t *role)
{
    int id = get_pixel_format(avc_context(ctx)->h, force);
    *native = id;
    *role = avc_format_id(id);
    return true;
}

bool vvactx_aspect_changed(uint64_t ctx, uint64_t *different)
{
    const H264Context *h = avc_context(ctx)->h;
    *different = !!av_cmp_q(h->ps.sps->vui.sar, h->avctx->sample_aspect_ratio);
    return true;
}

bool vvactx_publish_profile(uint64_t ctx)
{
    H264Context *h = avc_context(ctx)->h;
    const SPS *s = h->ps.sps;
    h->avctx->profile = ff_h264_get_profile(s);
    h->avctx->level = s->level_idc;
    h->avctx->refs = s->ref_frame_count;
    return true;
}

bool vvactx_publish_grid(uint64_t ctx, uint64_t w, uint64_t h, uint64_t count, uint64_t stride,
                         uint64_t bstride, uint64_t yshift, uint64_t width, uint64_t height)
{
    H264Context *c = avc_context(ctx)->h;
    c->mb_width = w;
    c->mb_height = h;
    c->mb_num = count;
    c->mb_stride = stride;
    c->b_stride = bstride;
    c->chroma_y_shift = yshift;
    c->width = width;
    c->height = height;
    return true;
}

bool vvactx_crop(uint64_t ctx)
{
    init_dimensions(avc_context(ctx)->h);
    return true;
}

bool vvactx_color_state(uint64_t ctx, uint64_t *signal, uint64_t *full, uint64_t *descr,
                        uint64_t *matrix, uint64_t *current, uint64_t *alt)
{
    H264Context *h = avc_context(ctx)->h;
    const H2645VUI *v = &h->ps.sps->vui;
    *signal = v->video_signal_type_present_flag;
    *full = v->video_full_range_flag > 0;
    *descr = v->colour_description_present_flag;
    *matrix = v->matrix_coeffs;
    *current = h->avctx->colorspace;
    *alt = h->sei.common.alternative_transfer.present;
    return true;
}

bool vvactx_color_range(uint64_t ctx, uint64_t full)
{
    avc_context(ctx)->h->avctx->color_range = full ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    return true;
}

bool vvactx_color_description(uint64_t ctx)
{
    H264Context *h = avc_context(ctx)->h;
    const H2645VUI *v = &h->ps.sps->vui;
    h->avctx->color_primaries = v->colour_primaries;
    h->avctx->color_trc = v->transfer_characteristics;
    h->avctx->colorspace = v->matrix_coeffs;
    return true;
}

bool vvactx_alt_transfer(uint64_t ctx, uint64_t *preferred, uint64_t *known)
{
    const H264Context *h = avc_context(ctx)->h;
    *preferred = h->sei.common.alternative_transfer.preferred_transfer_characteristics;
    *known = av_color_transfer_name(*preferred) != NULL;
    return true;
}

bool vvactx_color_transfer(uint64_t ctx, uint64_t code)
{
    avc_context(ctx)->h->avctx->color_trc = code;
    return true;
}

bool vvactx_chroma_location(uint64_t ctx)
{
    H264Context *h = avc_context(ctx)->h;
    h->avctx->chroma_sample_location = h->ps.sps->vui.chroma_location;
    return true;
}

bool vvactx_primary_slice(uint64_t ctx, uint64_t first)
{
    av_assert1(first);
    return true;
}

bool vvactx_flush(uint64_t ctx)
{
    ff_h264_flush_change(avc_context(ctx)->h);
    return true;
}

bool vvactx_set_format(uint64_t ctx, uint64_t value)
{
    H264Context *h = avc_context(ctx)->h;
    h->avctx->pix_fmt = value;
    av_log(h->avctx, AV_LOG_VERBOSE, "Reinit context to %dx%d, pix_fmt: %s\n",
           h->width, h->height, av_get_pix_fmt_name(h->avctx->pix_fmt));
    return true;
}

static int h264_slice_header_init(H264Context *h)
{
    AvcDecoderContext c = { h, NULL };
    uint64_t rc;
    av_assert0(vive_avc_context_header((uintptr_t)&c, h->ps.sps != NULL, &rc));
    return (int)rc;
}

static int h264_init_ps(H264Context *h, const H264SliceContext *sl, int first)
{
    AvcDecoderContext c = { h, sl };
    uint64_t rc;
    av_assert0(vive_avc_context_parameters((uintptr_t)&c, first, &rc));
    return (int)rc;
}
