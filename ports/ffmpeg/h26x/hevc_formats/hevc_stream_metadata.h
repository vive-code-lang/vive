/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_hfmt_extent(uint64_t ref, uint64_t *w, uint64_t *h, uint64_t *left, uint64_t *right,
                         uint64_t *top, uint64_t *bottom)
{
    const HEVCSPS *sps = hevc_formats(ref)->sps;
    *w = sps->width;
    *h = sps->height;
    *left = sps->output_window.left_offset;
    *right = sps->output_window.right_offset;
    *top = sps->output_window.top_offset;
    *bottom = sps->output_window.bottom_offset;
    return true;
}

bool ff_vive_hfmt_basic(uint64_t ref, uint64_t w, uint64_t h)
{
    FFViveHevcFormats *j = hevc_formats(ref);
    const HEVCSPS *sps = j->sps;
    AVCodecContext *c = j->s->avctx;
    c->pix_fmt = sps->pix_fmt;
    c->coded_width = sps->width;
    c->coded_height = sps->height;
    c->width = w;
    c->height = h;
    c->has_b_frames = sps->temporal_layer[sps->max_sub_layers - 1].num_reorder_pics;
    c->profile = sps->ptl.general_ptl.profile_idc;
    c->level = sps->ptl.general_ptl.level_idc;
    ff_set_sar(c, sps->vui.common.sar);
    return true;
}

bool ff_vive_hfmt_signal(uint64_t ref, uint64_t *signal, uint64_t *full, uint64_t *colour,
                         uint64_t *primaries, uint64_t *trc, uint64_t *matrix)
{
    const HEVCSPS *sps = hevc_formats(ref)->sps;
    *signal = sps->vui.common.video_signal_type_present_flag;
    *full = sps->vui.common.video_full_range_flag;
    *colour = sps->vui.common.colour_description_present_flag;
    *primaries = sps->vui.common.colour_primaries;
    *trc = sps->vui.common.transfer_characteristics;
    *matrix = sps->vui.common.matrix_coeffs;
    return true;
}

bool ff_vive_hfmt_colour(uint64_t ref, uint64_t full, uint64_t primaries, uint64_t trc, uint64_t matrix)
{
    AVCodecContext *c = hevc_formats(ref)->s->avctx;
    c->color_range = full ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    c->color_primaries = primaries;
    c->color_trc = trc;
    c->colorspace = matrix;
    return true;
}

bool ff_vive_hfmt_chroma(uint64_t ref, uint64_t *sampling, uint64_t *loc, uint64_t *top)
{
    const HEVCSPS *sps = hevc_formats(ref)->sps;
    *sampling = sps->chroma_format_idc;
    *loc = sps->vui.common.chroma_loc_info_present_flag;
    *top = sps->vui.common.chroma_sample_loc_type_top_field;
    return true;
}

bool ff_vive_hfmt_location(uint64_t ref, uint64_t loc)
{
    hevc_formats(ref)->s->avctx->chroma_sample_location = loc;
    return true;
}

bool ff_vive_hfmt_clocks(uint64_t ref, uint64_t *has_vps, uint64_t *vtick, uint64_t *vscale,
                         uint64_t *has_vui, uint64_t *stick, uint64_t *sscale)
{
    const HEVCSPS *sps = hevc_formats(ref)->sps;
    const HEVCVPS *vps = sps->vps;
    *has_vps = vps->vps_timing_info_present_flag;
    *vtick = vps->vps_num_units_in_tick;
    *vscale = vps->vps_time_scale;
    *has_vui = sps->vui.vui_timing_info_present_flag;
    *stick = sps->vui.vui_num_units_in_tick;
    *sscale = sps->vui.vui_time_scale;
    return true;
}

bool ff_vive_hfmt_rate(uint64_t ref, uint64_t num, uint64_t den)
{
    AVRational *rate = &hevc_formats(ref)->s->avctx->framerate;
    av_reduce(&rate->den, &rate->num, num, den, 1 << 30);
    return true;
}

bool ff_vive_hfmt_sei(uint64_t ref, uint64_t *captions, uint64_t *alternative, uint64_t *value,
                      uint64_t *grain, uint64_t *aom)
{
    const HEVCContext *s = hevc_formats(ref)->s;
    *captions = s->sei.common.a53_caption.buf_ref != NULL;
    *alternative = s->sei.common.alternative_transfer.present;
    *value = s->sei.common.alternative_transfer.preferred_transfer_characteristics;
    *grain = s->sei.common.film_grain_characteristics && s->sei.common.film_grain_characteristics->present;
    *aom = s->sei.common.aom_film_grain.enable;
    return true;
}

bool ff_vive_hfmt_props(uint64_t ref, uint64_t captions, uint64_t grain)
{
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
    AVCodecContext *c = hevc_formats(ref)->s->avctx;
    if (captions)
        c->properties |= FF_CODEC_PROPERTY_CLOSED_CAPTIONS;
    if (grain)
        c->properties |= FF_CODEC_PROPERTY_FILM_GRAIN;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    return true;
}

bool ff_vive_hfmt_known_transfer(uint64_t value, uint64_t *known)
{
    *known = av_color_transfer_name(value) != NULL;
    return true;
}

bool ff_vive_hfmt_transfer(uint64_t ref, uint64_t value)
{
    hevc_formats(ref)->s->avctx->color_trc = value;
    return true;
}

static void export_stream_params(HEVCContext *s, const HEVCSPS *sps)
{
    FFViveHevcFormats job = { .s = s, .sps = sps };
    vive_hevc_export_stream((uintptr_t)&job);
}

static int export_stream_params_from_sei(HEVCContext *s)
{
    FFViveHevcFormats job = { .s = s };
    return vive_hevc_export_stream_sei((uintptr_t)&job) ? 0 : AVERROR_INVALIDDATA;
}
