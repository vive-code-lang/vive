/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int hevc_update_thread_context(AVCodecContext *dst, const AVCodecContext *src)
{
    uint64_t status;
    return vive_hevc_thread_update((uintptr_t)dst->priv_data, (uintptr_t)src->priv_data, &status)
           ? (int32_t)status : AVERROR_INVALIDDATA;
}

bool ff_vive_hthread_live(uint64_t frame, uint64_t *present)
{
    *present = ht_frame(frame)->f != NULL;
    return true;
}
bool ff_vive_hthread_progress(uint64_t dst, uint64_t src)
{
    ff_progress_frame_ref(&ht_frame(dst)->tf, &ht_frame(src)->tf);
    return true;
}
bool ff_vive_hthread_has_grain(uint64_t frame, uint64_t *needed)
{
    *needed = ht_frame(frame)->needs_fg;
    return true;
}
bool ff_vive_hthread_grain(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (uint32_t)av_frame_ref(ht_frame(dst)->frame_grain, ht_frame(src)->frame_grain);
    return true;
}
bool ff_vive_hthread_mark_grain(uint64_t frame)
{
    ht_frame(frame)->needs_fg = 1;
    return true;
}
bool ff_vive_hthread_retain(uint64_t dst, uint64_t src, uint64_t kind)
{
    HEVCFrame *d = ht_frame(dst);
    const HEVCFrame *s = ht_frame(src);
    switch (kind) {
    case 0: d->pps = av_refstruct_ref_c(s->pps); break;
    case 1: d->tab_mvf = av_refstruct_ref(s->tab_mvf); break;
    case 2: d->rpl_tab = av_refstruct_ref(s->rpl_tab); break;
    case 3: d->rpl = av_refstruct_ref(s->rpl); break;
    }
    return true;
}
bool ff_vive_hthread_frame_fields(uint64_t dst, uint64_t src)
{
    HEVCFrame *d = ht_frame(dst);
    const HEVCFrame *s = ht_frame(src);
    d->nb_rpl_elems = s->nb_rpl_elems;
    d->poc = s->poc;
    d->ctb_count = s->ctb_count;
    d->flags = s->flags;
    d->base_layer_frame = s->base_layer_frame;
    return true;
}
bool ff_vive_hthread_hardware(uint64_t dst, uint64_t src)
{
    av_refstruct_replace(&ht_frame(dst)->hwaccel_picture_private, ht_frame(src)->hwaccel_picture_private);
    return true;
}
bool ff_vive_hthread_active_sps(uint64_t layer, uint64_t *p)
{
    *p = (uintptr_t)ht_layer(layer)->sps;
    return true;
}
bool ff_vive_hthread_change_sps(uint64_t dst, uint64_t layer, uint64_t parameter, uint64_t *status)
{
    *status = (uint32_t)set_sps(ht_ctx(dst), ht_layer(layer), (const HEVCSPS *)(uintptr_t)parameter);
    return true;
}
bool ff_vive_hthread_ps_count(uint64_t ctx, uint64_t kind, uint64_t *count)
{
    const HEVCParamSets *p = &ht_ctx(ctx)->ps;
    const unsigned sizes[] = {
        FF_ARRAY_ELEMS(p->vps_list), FF_ARRAY_ELEMS(p->sps_list), FF_ARRAY_ELEMS(p->pps_list)
    };
    *count = sizes[kind];
    return true;
}
bool ff_vive_hthread_replace_ps(uint64_t dst, uint64_t src, uint64_t kind, uint64_t i)
{
    HEVCParamSets *d = &ht_ctx(dst)->ps;
    const HEVCParamSets *s = &ht_ctx(src)->ps;
    switch (kind) {
    case 0: av_refstruct_replace(&d->vps_list[i], s->vps_list[i]); break;
    case 1: av_refstruct_replace(&d->sps_list[i], s->sps_list[i]); break;
    case 2: av_refstruct_replace(&d->pps_list[i], s->pps_list[i]); break;
    }
    return true;
}
bool ff_vive_hthread_clear_pps(uint64_t ctx)
{
    av_refstruct_unref(&ht_ctx(ctx)->pps);
    return true;
}
bool ff_vive_hthread_stream_fields(uint64_t dst, uint64_t src)
{
    HEVCContext *d = ht_ctx(dst);
    const HEVCContext *s = ht_ctx(src);
    d->poc_tid0 = s->poc_tid0;
    d->eos = s->eos;
    d->no_rasl_output_flag = s->no_rasl_output_flag;
    d->is_nalff = s->is_nalff;
    d->nal_length_size = s->nal_length_size;
    d->layers_active_decode = s->layers_active_decode;
    d->layers_active_output = s->layers_active_output;
    d->film_grain_warning_shown = s->film_grain_warning_shown;
    return true;
}
bool ff_vive_hthread_view_counts(uint64_t dst, uint64_t src, uint64_t *old, uint64_t *new_count)
{
    *old = ht_ctx(dst)->nb_view_ids;
    *new_count = ht_ctx(src)->nb_view_ids;
    return true;
}
bool ff_vive_hthread_equal_views(uint64_t dst, uint64_t src, uint64_t count, uint64_t *equal)
{
    const HEVCContext *d = ht_ctx(dst), *s = ht_ctx(src);
    size_t bytes = count * sizeof(*d->view_ids);
    return vive_hevc_thread_views_equal((const uint8_t *)d->view_ids, bytes,
                                        (const uint8_t *)s->view_ids, bytes, equal);
}
bool ff_vive_hthread_drop_views(uint64_t dst)
{
    HEVCContext *d = ht_ctx(dst);
    av_freep(&d->view_ids);
    d->nb_view_ids = 0;
    return true;
}
bool ff_vive_hthread_duplicate_views(uint64_t dst, uint64_t src, uint64_t count)
{
    HEVCContext *d = ht_ctx(dst);
    const HEVCContext *s = ht_ctx(src);
    d->view_ids = av_memdup(s->view_ids, count * sizeof(*s->view_ids));
    if (!d->view_ids)
        return false;
    d->nb_view_ids = count;
    return true;
}
bool ff_vive_hthread_replace_sei(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (uint32_t)ff_h2645_sei_ctx_replace(&ht_ctx(dst)->sei.common, &ht_ctx(src)->sei.common);
    return true;
}
bool ff_vive_hthread_payload(uint64_t dst, uint64_t src, uint64_t kind, uint64_t *status)
{
    HEVCContext *d = ht_ctx(dst);
    const HEVCContext *s = ht_ctx(src);
    AVBufferRef **targets[] = { &d->sei.common.dynamic_hdr_plus.info, &d->rpu_buf,
                                &d->sei.common.dynamic_hdr_vivid.info };
    const AVBufferRef *sources[] = { s->sei.common.dynamic_hdr_plus.info, s->rpu_buf,
                                     s->sei.common.dynamic_hdr_vivid.info };
    *status = (uint32_t)av_buffer_replace(targets[kind], sources[kind]);
    return true;
}
bool ff_vive_hthread_replace_dovi(uint64_t dst, uint64_t src)
{
    ff_dovi_ctx_replace(&ht_ctx(dst)->dovi_ctx, &ht_ctx(src)->dovi_ctx);
    return true;
}
bool ff_vive_hthread_sei_fields(uint64_t dst, uint64_t src)
{
    HEVCContext *d = ht_ctx(dst);
    const HEVCContext *s = ht_ctx(src);
    d->sei.common.frame_packing = s->sei.common.frame_packing;
    d->sei.common.display_orientation = s->sei.common.display_orientation;
    d->sei.common.alternative_transfer = s->sei.common.alternative_transfer;
    d->sei.tdrdi = s->sei.tdrdi;
    d->sei.recovery_point = s->sei.recovery_point;
    d->recovery_poc = s->recovery_poc;
    return true;
}
