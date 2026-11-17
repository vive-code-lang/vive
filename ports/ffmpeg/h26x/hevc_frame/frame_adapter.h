/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_frame.h>

static inline HEVCContext *hf_ctx(uint64_t p) { return (HEVCContext *)(uintptr_t)p; }
static inline HEVCLayerContext *hf_layer(uint64_t p) { return (HEVCLayerContext *)(uintptr_t)p; }
static inline const HEVCSPS *hf_sps(uint64_t p) { return (const HEVCSPS *)(uintptr_t)p; }
static inline const HEVCPPS *hf_pps(uint64_t p) { return (const HEVCPPS *)(uintptr_t)p; }

bool ff_vive_hstart_initial(uint64_t ctx, uint64_t layer, uint64_t *pps, uint64_t *sps,
                            uint64_t *base, uint64_t *changed, uint64_t *nal, uint64_t *eos,
                            uint64_t *decode, uint64_t *output)
{
    const HEVCContext *s = hf_ctx(ctx);
    const HEVCPPS *p = s->ps.pps_list[s->sh.pps_id];
    *pps = (uintptr_t)p; *sps = (uintptr_t)p->sps;
    *base = hf_layer(layer) == &s->layers[0];
    *changed = p->sps->vps != s->vps;
    *nal = s->nal_unit_type; *eos = s->last_eos;
    *decode = s->layers_active_decode; *output = s->layers_active_output;
    return true;
}

bool ff_vive_hstart_error(uint64_t ctx, uint64_t why, uint64_t *status)
{
    static const char *const errors[] = {
        "VPS changed in a non-base layer\n",
        "Access unit starts with a non-base layer frame\n",
        "Base/non-base layer SPS have unsupported parameter combination\n"
    };
    av_log(hf_ctx(ctx)->avctx, AV_LOG_ERROR, "%s", errors[why]);
    *status = (uint32_t)(why == 2 ? AVERROR(ENOSYS) : AVERROR_INVALIDDATA);
    return true;
}

bool ff_vive_hstart_set_sps(uint64_t ctx, uint64_t layer, uint64_t sps, uint64_t *status)
{
    *status = (uint32_t)set_sps(hf_ctx(ctx), hf_layer(layer), hf_sps(sps));
    return true;
}
bool ff_vive_hstart_retain_pps(uint64_t ctx, uint64_t pps)
{
    av_refstruct_replace(&hf_ctx(ctx)->pps, hf_pps(pps));
    return true;
}
bool ff_vive_hstart_layer_sps(uint64_t layer, uint64_t *sps)
{
    *sps = (uintptr_t)hf_layer(layer)->sps;
    return true;
}
bool ff_vive_hstart_base_sps(uint64_t ctx, uint64_t *sps)
{
    *sps = (uintptr_t)hf_ctx(ctx)->layers[0].sps;
    return true;
}
bool ff_vive_hstart_format(uint64_t parameter, uint64_t *pixel, uint64_t *width,
                           uint64_t *height, uint64_t *signal)
{
    const HEVCSPS *sps = hf_sps(parameter);
    *pixel = sps->pix_fmt; *width = sps->width; *height = sps->height;
    *signal = sps->vui.common.video_signal_type_present_flag;
    return true;
}
bool ff_vive_hstart_ranges(uint64_t *limited, uint64_t *full)
{
    *limited = AV_PIX_FMT_YUV420P; *full = AV_PIX_FMT_YUVJ420P;
    return true;
}
bool ff_vive_hstart_alpha(uint64_t ctx, uint64_t *alpha)
{
    *alpha = ff_hevc_is_alpha_video(hf_ctx(ctx));
    return true;
}
bool ff_vive_hstart_clear_refs(uint64_t layer)
{
    ff_hevc_clear_refs(hf_layer(layer));
    return true;
}
bool ff_vive_hstart_export_params(uint64_t ctx, uint64_t sps)
{
    export_stream_params(hf_ctx(ctx), hf_sps(sps));
    return true;
}
bool ff_vive_hstart_choose_format(uint64_t ctx, uint64_t sps, uint64_t *status)
{
    *status = (uint32_t)get_format(hf_ctx(ctx), hf_sps(sps));
    return true;
}
bool ff_vive_hstart_map_sizes(uint64_t layer, uint64_t sps, uint64_t *bsw, uint64_t *bsh,
                              uint64_t *tbw, uint64_t *tbh, uint64_t *puw, uint64_t *puh)
{
    const HEVCLayerContext *l = hf_layer(layer);
    const HEVCSPS *p = hf_sps(sps);
    *bsw = l->bs_width; *bsh = l->bs_height;
    *tbw = p->min_tb_width; *tbh = p->min_tb_height;
    *puw = p->min_pu_width; *puh = p->min_pu_height;
    return true;
}
bool ff_vive_hstart_picture_size(uint64_t sps, uint64_t *width, uint64_t *height,
                                 uint64_t *min_cb, uint64_t *address_bytes)
{
    const HEVCSPS *p = hf_sps(sps);
    *width = p->width; *height = p->height; *min_cb = p->log2_min_cb_size;
    *address_bytes = sizeof(*((HEVCLayerContext *)0)->tab_slice_address);
    return true;
}
bool ff_vive_hstart_fill(uint64_t layer, uint64_t kind, uint64_t count, uint64_t byte)
{
    HEVCLayerContext *l = hf_layer(layer);
    void *maps[] = { l->horizontal_bs, l->vertical_bs, l->cbf_luma, l->is_pcm, l->tab_slice_address };
    return vive_hevc_frame_fill(maps[kind], count, byte);
}
bool ff_vive_hstart_begin(uint64_t ctx, uint64_t *poc)
{
    HEVCContext *s = hf_ctx(ctx);
    s->slice_idx = 0; s->first_nal_type = s->nal_unit_type; s->poc = s->sh.poc;
    *poc = (uint32_t)s->poc;
    return true;
}
bool ff_vive_hstart_irap(uint64_t ctx, uint64_t suppress)
{
    HEVCContext *s = hf_ctx(ctx);
    s->no_rasl_output_flag = suppress; s->recovery_poc = HEVC_RECOVERY_END;
    return true;
}
bool ff_vive_hstart_recovery(uint64_t ctx, uint64_t *previous, uint64_t *present,
                             uint64_t *distance, uint64_t *temporal)
{
    const HEVCContext *s = hf_ctx(ctx);
    *previous = (uint32_t)s->recovery_poc; *present = s->sei.recovery_point.has_recovery_poc;
    *distance = (uint32_t)s->sei.recovery_point.recovery_poc_cnt; *temporal = s->temporal_id;
    return true;
}
bool ff_vive_hstart_set_recovery(uint64_t ctx, uint64_t poc)
{
    hf_ctx(ctx)->recovery_poc = (int32_t)poc;
    return true;
}
bool ff_vive_hstart_tid0(uint64_t ctx, uint64_t poc)
{
    hf_ctx(ctx)->poc_tid0 = (int32_t)poc;
    return true;
}
bool ff_vive_hstart_tiles(uint64_t pps, uint64_t *enabled)
{
    *enabled = hf_pps(pps)->tiles_enabled_flag;
    return true;
}
bool ff_vive_hstart_column(uint64_t pps, uint64_t sps, uint64_t *count, uint64_t *shift)
{
    *count = hf_pps(pps)->column_width[0]; *shift = hf_sps(sps)->log2_ctb_size;
    return true;
}
bool ff_vive_hstart_tile_end(uint64_t ctx, uint64_t end)
{
    hf_ctx(ctx)->local_ctx[0].end_of_tiles_x = end;
    return true;
}
bool ff_vive_hstart_discard(uint64_t ctx, uint64_t *discard)
{
    *discard = hf_ctx(ctx)->sh.no_output_of_prior_pics_flag;
    return true;
}
bool ff_vive_hstart_output(uint64_t ctx, uint64_t decode, uint64_t output, uint64_t reorder,
                           uint64_t maximum, uint64_t discard, uint64_t *status)
{
    *status = (uint32_t)ff_hevc_output_frames(hf_ctx(ctx), decode, output, reorder, maximum, discard);
    return true;
}
bool ff_vive_hstart_export_sei(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)export_stream_params_from_sei(hf_ctx(ctx));
    return true;
}
bool ff_vive_hstart_new_ref(uint64_t ctx, uint64_t layer, uint64_t poc, uint64_t *status)
{
    *status = (uint32_t)ff_hevc_set_new_ref(hf_ctx(ctx), hf_layer(layer), (int32_t)poc);
    return true;
}
bool ff_vive_hstart_rps(uint64_t ctx, uint64_t layer, uint64_t *status)
{
    *status = (uint32_t)ff_hevc_frame_rps(hf_ctx(ctx), hf_layer(layer));
    return true;
}
bool ff_vive_hstart_failed_rps(uint64_t ctx)
{
    av_log(hf_ctx(ctx)->avctx, AV_LOG_ERROR, "Error constructing the frame RPS.\n");
    return true;
}
bool ff_vive_hstart_key(uint64_t ctx, uint64_t key)
{
    AVFrame *f = hf_ctx(ctx)->cur_frame->f;
    f->flags = (f->flags & ~AV_FRAME_FLAG_KEY) | (key * AV_FRAME_FLAG_KEY);
    return true;
}
bool ff_vive_hstart_grain(uint64_t ctx, uint64_t *h274, uint64_t *aom, uint64_t *exported, uint64_t *hardware)
{
    const HEVCContext *s = hf_ctx(ctx);
    const H2645SEIFilmGrainCharacteristics *params = s->sei.common.film_grain_characteristics;
    *h274 = params && params->present; *aom = s->sei.common.aom_film_grain.enable;
    *exported = s->avctx->export_side_data & AV_CODEC_EXPORT_DATA_FILM_GRAIN;
    *hardware = s->avctx->hwaccel != NULL;
    return true;
}
bool ff_vive_hstart_needs_grain(uint64_t ctx, uint64_t *needed)
{
    *needed = hf_ctx(ctx)->cur_frame->needs_fg;
    return true;
}
bool ff_vive_hstart_grain_flag(uint64_t ctx, uint64_t needed)
{
    hf_ctx(ctx)->cur_frame->needs_fg = needed;
    return true;
}
bool ff_vive_hstart_metadata(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)set_side_data(hf_ctx(ctx));
    return true;
}
bool ff_vive_hstart_h274(uint64_t ctx, uint64_t *supported)
{
    const HEVCContext *s = hf_ctx(ctx);
    *supported = ff_h274_film_grain_params_supported(s->sei.common.film_grain_characteristics->model_id,
                                                     s->cur_frame->f->format);
    return true;
}
bool ff_vive_hstart_selected(uint64_t ctx, uint64_t *selected)
{
    *selected = av_film_grain_params_select(hf_ctx(ctx)->cur_frame->f) != NULL;
    return true;
}
bool ff_vive_hstart_grain_warning(uint64_t ctx)
{
    HEVCContext *s = hf_ctx(ctx);
    av_log_once(s->avctx, AV_LOG_WARNING, AV_LOG_DEBUG, &s->film_grain_warning_shown,
                "Unsupported film grain parameters. Ignoring film grain.\n");
    return true;
}
bool ff_vive_hstart_grain_shape(uint64_t ctx)
{
    HEVCFrame *ref = hf_ctx(ctx)->cur_frame;
    ref->frame_grain->format = ref->f->format;
    ref->frame_grain->width = ref->f->width; ref->frame_grain->height = ref->f->height;
    return true;
}
bool ff_vive_hstart_alloc_grain(uint64_t ctx, uint64_t *status)
{
    HEVCContext *s = hf_ctx(ctx);
    *status = (uint32_t)ff_thread_get_buffer(s->avctx, s->cur_frame->frame_grain, 0);
    return true;
}
bool ff_vive_hstart_props(uint64_t ctx, uint64_t *status)
{
    HEVCFrame *ref = hf_ctx(ctx)->cur_frame;
    *status = (uint32_t)av_frame_copy_props(ref->frame_grain, ref->f);
    return true;
}
bool ff_vive_hstart_slice(uint64_t ctx, uint64_t *type)
{
    *type = hf_ctx(ctx)->sh.slice_type;
    return true;
}
bool ff_vive_hstart_picture_type(uint64_t ctx, uint64_t type)
{
    hf_ctx(ctx)->cur_frame->f->pict_type = type;
    return true;
}
bool ff_vive_hstart_delivery(uint64_t ctx, uint64_t sps, uint64_t *decode, uint64_t *output,
                             uint64_t *reorder, uint64_t *maximum, uint64_t *hardware)
{
    const HEVCContext *s = hf_ctx(ctx);
    const HEVCSPS *p = hf_sps(sps);
    *decode = s->layers_active_decode; *output = s->layers_active_output;
    *reorder = p->temporal_layer[p->max_sub_layers - 1].num_reorder_pics;
    *maximum = p->temporal_layer[p->max_sub_layers - 1].max_dec_pic_buffering;
    *hardware = s->avctx->hwaccel != NULL;
    return true;
}
bool ff_vive_hstart_hardware(uint64_t ctx, uint64_t *status)
{
    AVCodecContext *avctx = hf_ctx(ctx)->avctx;
    *status = (uint32_t)FF_HW_CALL(avctx, start_frame, avctx->internal->in_pkt->buf, NULL, 0);
    return true;
}
bool ff_vive_hstart_find_setup(uint64_t ctx, uint64_t *index)
{
    *index = find_finish_setup_nal(hf_ctx(ctx));
    return true;
}
bool ff_vive_hstart_store_setup(uint64_t ctx, uint64_t index)
{
    hf_ctx(ctx)->finish_setup_nal_idx = index;
    return true;
}
bool ff_vive_hstart_setup_index(uint64_t ctx, uint64_t *index)
{
    *index = hf_ctx(ctx)->finish_setup_nal_idx;
    return true;
}
bool ff_vive_hstart_finish(uint64_t ctx)
{
    ff_thread_finish_setup(hf_ctx(ctx)->avctx);
    return true;
}
bool ff_vive_hstart_layer_frame(uint64_t layer, uint64_t *ref)
{
    *ref = (uintptr_t)hf_layer(layer)->cur_frame;
    return true;
}
bool ff_vive_hstart_unref(uint64_t frame)
{
    ff_hevc_unref_frame((HEVCFrame *)(uintptr_t)frame, ~0);
    return true;
}
bool ff_vive_hstart_clear_current(uint64_t ctx, uint64_t layer)
{
    HEVCContext *s = hf_ctx(ctx);
    hf_layer(layer)->cur_frame = NULL;
    s->cur_frame = s->collocated_ref = NULL;
    return true;
}
