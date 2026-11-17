/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_threads.h>

static inline HEVCContext *ht_ctx(uint64_t p) { return (HEVCContext *)(uintptr_t)p; }
static inline HEVCLayerContext *ht_layer(uint64_t p) { return (HEVCLayerContext *)(uintptr_t)p; }
static inline HEVCFrame *ht_frame(uint64_t p) { return (HEVCFrame *)(uintptr_t)p; }
static inline AVCodecContext *ht_av(uint64_t p) { return (AVCodecContext *)(uintptr_t)p; }

static av_cold int hevc_decode_init(AVCodecContext *avctx)
{
    uint64_t status;
    return vive_hevc_thread_init((uintptr_t)avctx->priv_data, (uintptr_t)avctx, &status)
           ? (int32_t)status : AVERROR_INVALIDDATA;
}

static av_cold int hevc_decode_free(AVCodecContext *avctx)
{
    vive_hevc_thread_close((uintptr_t)avctx->priv_data);
    return 0;
}

static av_cold void hevc_decode_flush(AVCodecContext *avctx)
{
    vive_hevc_thread_flush((uintptr_t)avctx->priv_data, (uintptr_t)avctx);
}

bool ff_vive_hthread_dimensions(uint64_t ctx, uint64_t *layers, uint64_t *slots)
{
    *layers = FF_ARRAY_ELEMS(ht_ctx(ctx)->layers);
    *slots = FF_ARRAY_ELEMS(ht_ctx(ctx)->layers[0].DPB);
    return true;
}
bool ff_vive_hthread_layer(uint64_t ctx, uint64_t n, uint64_t *layer)
{
    *layer = (uintptr_t)&ht_ctx(ctx)->layers[n];
    return true;
}
bool ff_vive_hthread_frame(uint64_t layer, uint64_t i, uint64_t *frame)
{
    *frame = (uintptr_t)&ht_layer(layer)->DPB[i];
    return true;
}
bool ff_vive_hthread_unref_frame(uint64_t frame)
{
    ff_hevc_unref_frame(ht_frame(frame), ~0);
    return true;
}
bool ff_vive_hthread_no_memory(uint64_t *status)
{
    *status = (uint32_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_hthread_bind(uint64_t ctx, uint64_t av)
{
    ht_ctx(ctx)->avctx = ht_av(av);
    return true;
}
bool ff_vive_hthread_allocate_local(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->local_ctx = av_mallocz(sizeof(*s->local_ctx));
    return s->local_ctx != NULL;
}
bool ff_vive_hthread_initialize_local(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->nb_local_ctx = 1;
    s->local_ctx[0].parent = s;
    s->local_ctx[0].logctx = s->avctx;
    s->local_ctx[0].common_cabac_state = &s->cabac;
    return true;
}
bool ff_vive_hthread_allocate_fifo(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->output_fifo = av_container_fifo_alloc_avframe(0);
    return s->output_fifo != NULL;
}
bool ff_vive_hthread_allocate_grain(uint64_t frame)
{
    HEVCFrame *f = ht_frame(frame);
    f->frame_grain = av_frame_alloc();
    return f->frame_grain != NULL;
}
bool ff_vive_hthread_allocate_md5(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->md5_ctx = av_md5_alloc();
    return s->md5_ctx != NULL;
}
bool ff_vive_hthread_init_bswap(uint64_t ctx)
{
    ff_bswapdsp_init(&ht_ctx(ctx)->bdsp);
    return true;
}
bool ff_vive_hthread_init_stream(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->dovi_ctx.logctx = s->avctx;
    s->eos = 0;
    return true;
}
bool ff_vive_hthread_begin(uint64_t ctx)
{
    HEVCContext *s = ht_ctx(ctx);
    s->sei.picture_timing.picture_struct = 0;
    s->eos = 1;
    atomic_init(&s->wpp_err, 0);
    return true;
}
bool ff_vive_hthread_init_options(uint64_t av, uint64_t *copy, uint64_t *extra)
{
    const AVCodecContext *c = ht_av(av);
    *copy = c->internal->is_copy;
    *extra = c->extradata != NULL && c->extradata_size > 0;
    return true;
}
bool ff_vive_hthread_read_extra(uint64_t ctx, uint64_t *status)
{
    HEVCContext *s = ht_ctx(ctx);
    *status = (uint32_t)hevc_decode_extradata(s, s->avctx->extradata, s->avctx->extradata_size, 1);
    return true;
}
bool ff_vive_hthread_displays(uint64_t ctx, uint64_t *present, uint64_t *count)
{
    const HEVCSEITDRDI *d = &ht_ctx(ctx)->sei.tdrdi;
    *present = d->present;
    *count = d->num_ref_displays;
    return true;
}
bool ff_vive_hthread_allocate_displays(uint64_t count, uint64_t *table, uint64_t *size)
{
    size_t bytes = 0;
    *table = (uintptr_t)av_tdrdi_alloc(count, &bytes);
    *size = bytes;
    return true;
}
bool ff_vive_hthread_own_displays(uint64_t table, uint64_t size, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_buffer_create((uint8_t *)(uintptr_t)table, size, NULL, NULL, 0);
    return true;
}
bool ff_vive_hthread_free_displays(uint64_t table)
{
    av_free((void *)(uintptr_t)table);
    return true;
}
bool ff_vive_hthread_display_header(uint64_t ctx, uint64_t table)
{
    const HEVCSEITDRDI *src = &ht_ctx(ctx)->sei.tdrdi;
    AV3DReferenceDisplaysInfo *dst = (AV3DReferenceDisplaysInfo *)(uintptr_t)table;
    dst->prec_ref_display_width = src->prec_ref_display_width;
    dst->ref_viewing_distance_flag = src->ref_viewing_distance_flag;
    dst->prec_ref_viewing_dist = src->prec_ref_viewing_dist;
    dst->num_ref_displays = src->num_ref_displays;
    return true;
}
bool ff_vive_hthread_display_entry(uint64_t ctx, uint64_t table, uint64_t i)
{
    const HEVCSEITDRDI *src = &ht_ctx(ctx)->sei.tdrdi;
    AV3DReferenceDisplay *dst = av_tdrdi_get_display((AV3DReferenceDisplaysInfo *)(uintptr_t)table, i);
    dst->left_view_id = src->left_view_id[i];
    dst->right_view_id = src->right_view_id[i];
    dst->exponent_ref_display_width = src->exponent_ref_display_width[i];
    dst->mantissa_ref_display_width = src->mantissa_ref_display_width[i];
    dst->exponent_ref_viewing_distance = src->exponent_ref_viewing_distance[i];
    dst->mantissa_ref_viewing_distance = src->mantissa_ref_viewing_distance[i];
    dst->additional_shift_present_flag = src->additional_shift_present_flag[i];
    dst->num_sample_shift = src->num_sample_shift[i];
    return true;
}
bool ff_vive_hthread_publish_displays(uint64_t av, uint64_t buffer, uint64_t *status, uint64_t *remaining)
{
    AVCodecContext *c = ht_av(av);
    AVBufferRef *buf = (AVBufferRef *)(uintptr_t)buffer;
    *status = (uint32_t)ff_frame_new_side_data_from_buf_ext(c, &c->decoded_side_data, &c->nb_decoded_side_data,
                                                           AV_FRAME_DATA_3D_REFERENCE_DISPLAYS, &buf);
    *remaining = (uintptr_t)buf;
    return true;
}
bool ff_vive_hthread_drop_buffer(uint64_t buffer)
{
    AVBufferRef *buf = (AVBufferRef *)(uintptr_t)buffer;
    av_buffer_unref(&buf);
    return true;
}
bool ff_vive_hthread_common_sei(uint64_t ctx, uint64_t *status)
{
    HEVCContext *s = ht_ctx(ctx);
    *status = (uint32_t)ff_h2645_sei_to_context(s->avctx, &s->sei.common);
    return true;
}
bool ff_vive_hthread_coded_dovi(uint64_t av, uint64_t *side, uint64_t *size, uint64_t *required)
{
    AVCodecContext *c = ht_av(av);
    HEVCContext *s = c->priv_data;
    const AVPacketSideData *sd = ff_get_coded_side_data(c, AV_PKT_DATA_DOVI_CONF);
    *side = (uintptr_t)sd;
    *size = sd ? sd->size : 0;
    *required = sizeof(s->dovi_ctx.cfg);
    return true;
}
bool ff_vive_hthread_copy_dovi(uint64_t ctx, uint64_t side)
{
    const AVPacketSideData *sd = (const AVPacketSideData *)(uintptr_t)side;
    ht_ctx(ctx)->dovi_ctx.cfg = *(AVDOVIDecoderConfigurationRecord *)sd->data;
    return true;
}

bool ff_vive_hthread_free_arrays(uint64_t layer)
{
    pic_arrays_free(ht_layer(layer));
    return true;
}
bool ff_vive_hthread_drop_sps(uint64_t layer)
{
    av_refstruct_unref(&ht_layer(layer)->sps);
    return true;
}
bool ff_vive_hthread_drop_parameters(uint64_t ctx, uint64_t kind)
{
    HEVCContext *s = ht_ctx(ctx);
    av_refstruct_unref(kind ? (void *)&s->pps : (void *)&s->vps);
    return true;
}
bool ff_vive_hthread_close_dovi(uint64_t ctx)
{
    ff_dovi_ctx_unref(&ht_ctx(ctx)->dovi_ctx);
    return true;
}
bool ff_vive_hthread_drop_rpu(uint64_t ctx)
{
    av_buffer_unref(&ht_ctx(ctx)->rpu_buf);
    return true;
}
bool ff_vive_hthread_free_memory(uint64_t ctx, uint64_t kind)
{
    HEVCContext *s = ht_ctx(ctx);
    void *fields[] = { &s->md5_ctx, &s->wpp_progress, &s->sh.entry_point_offset,
                       &s->sh.offset, &s->sh.size, &s->local_ctx };
    av_freep(fields[kind]);
    return true;
}
bool ff_vive_hthread_free_fifo(uint64_t ctx)
{
    av_container_fifo_free(&ht_ctx(ctx)->output_fifo);
    return true;
}
bool ff_vive_hthread_free_grain(uint64_t frame)
{
    av_frame_free(&ht_frame(frame)->frame_grain);
    return true;
}
bool ff_vive_hthread_free_ps(uint64_t ctx)
{
    ff_hevc_ps_uninit(&ht_ctx(ctx)->ps);
    return true;
}
bool ff_vive_hthread_progress_count(uint64_t ctx, uint64_t *count)
{
    *count = ht_ctx(ctx)->nb_wpp_progress;
    return true;
}
bool ff_vive_hthread_destroy_progress(uint64_t ctx, uint64_t i)
{
    ff_thread_progress_destroy(&ht_ctx(ctx)->wpp_progress[i]);
    return true;
}
bool ff_vive_hthread_free_packet(uint64_t ctx)
{
    ff_h2645_packet_uninit(&ht_ctx(ctx)->pkt);
    return true;
}
bool ff_vive_hthread_reset_sei(uint64_t ctx)
{
    ff_hevc_reset_sei(&ht_ctx(ctx)->sei);
    return true;
}
bool ff_vive_hthread_flush_dpb(uint64_t ctx)
{
    ff_hevc_flush_dpb(ht_ctx(ctx));
    return true;
}
bool ff_vive_hthread_flush_dovi(uint64_t ctx)
{
    ff_dovi_ctx_flush(&ht_ctx(ctx)->dovi_ctx);
    return true;
}
bool ff_vive_hthread_eos(uint64_t ctx)
{
    ht_ctx(ctx)->eos = 1;
    return true;
}
bool ff_vive_hthread_can_flush_hardware(uint64_t av, uint64_t *present)
{
    AVCodecContext *avctx = ht_av(av);
    *present = !!FF_HW_HAS_CB(avctx, flush);
    return true;
}
bool ff_vive_hthread_flush_hardware(uint64_t av)
{
    AVCodecContext *avctx = ht_av(av);
    FF_HW_SIMPLE_CALL(avctx, flush);
    return true;
}

#if HAVE_THREADS
#include <thread_copy_adapter.h>
#endif
