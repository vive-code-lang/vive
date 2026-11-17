/* SPDX-License-Identifier: LGPL-2.1-or-later
 * H.264 decoder storage projections. Copyright (c) 2003 Michael Niedermayer.
 */
#include "lifecycle_api.h"

static H264Context *vdcl_h(uint64_t h) { return (H264Context *)(uintptr_t)h; }
static H264SliceContext *vdcl_sl(uint64_t s) { return (H264SliceContext *)(uintptr_t)s; }
static H264Picture *vdcl_pic(uint64_t p) { return (H264Picture *)(uintptr_t)p; }
static AVCodecContext *vdcl_av(uint64_t a) { return (AVCodecContext *)(uintptr_t)a; }

/* Field addresses and element widths belong to the FFmpeg ABI. */
typedef struct VDCLTable { size_t member, element; } VDCLTable;
#define VDCL_TABLE(field) { offsetof(H264Context, field), sizeof(*((H264Context *)0)->field) }
static const VDCLTable vdcl_tables[] = {
    VDCL_TABLE(intra4x4_pred_mode), VDCL_TABLE(non_zero_count), VDCL_TABLE(slice_table_base),
    VDCL_TABLE(cbp_table), VDCL_TABLE(chroma_pred_mode_table), VDCL_TABLE(mvd_table[0]),
    VDCL_TABLE(mvd_table[1]), VDCL_TABLE(direct_table), VDCL_TABLE(list_counts),
    VDCL_TABLE(mb2b_xy), VDCL_TABLE(mb2br_xy), VDCL_TABLE(er.mb_index2xy),
    VDCL_TABLE(dc_val_base), VDCL_TABLE(er.error_status_table), VDCL_TABLE(er.er_temp_buffer),
};
#undef VDCL_TABLE

bool vdcl_alloc(uint64_t h, uint64_t field, uint64_t count)
{
    const VDCLTable *t = &vdcl_tables[field];
    void *value = av_calloc(count, t->element);
    memcpy((uint8_t *)vdcl_h(h) + t->member, &value, sizeof(value));
    return value != NULL;
}

bool vdcl_free(uint64_t h, uint64_t field)
{
    av_freep((uint8_t *)vdcl_h(h) + vdcl_tables[field].member);
    return true;
}

bool vdcl_pool_drop(uint64_t h, uint64_t field)
{
    H264Context *c = vdcl_h(h);
    AVRefStructPool **const pools[] = { &c->qscale_table_pool, &c->mb_type_pool,
        &c->motion_val_pool, &c->ref_index_pool, &c->decode_error_flags_pool };
    av_refstruct_pool_uninit(pools[field]);
    return true;
}

bool vdcl_slice(uint64_t h, uint64_t index, uint64_t *sl)
{
    *sl = (uintptr_t)&vdcl_h(h)->slice_ctx[index];
    return true;
}

bool vdcl_free_scratch(uint64_t s, uint64_t field)
{
    H264SliceContext *sl = vdcl_sl(s);
    void *const buffers[] = { &sl->bipred_scratchpad, &sl->edge_emu_buffer,
                               &sl->top_borders[0], &sl->top_borders[1] };
    av_freep(buffers[field]);
    return true;
}

bool vdcl_reset_scratch(uint64_t s)
{
    H264SliceContext *sl = vdcl_sl(s);
    sl->bipred_scratchpad_allocated = sl->edge_emu_buffer_allocated = 0;
    sl->top_borders_allocated[0] = sl->top_borders_allocated[1] = 0;
    return true;
}

bool vdcl_detach_table(uint64_t h) { vdcl_h(h)->slice_table = NULL; return true; }

bool vdcl_attach_tables(uint64_t h, uint64_t count, uint64_t byte, uint64_t offset)
{
    H264Context *c = vdcl_h(h);
    H264SliceContext *first = c->slice_ctx;
    first->intra4x4_pred_mode = c->intra4x4_pred_mode;
    first->mvd_table[0] = c->mvd_table[0];
    first->mvd_table[1] = c->mvd_table[1];
    memset(c->slice_table_base, (int)byte, count * sizeof(*c->slice_table_base));
    c->slice_table = c->slice_table_base + offset;
    return true;
}

bool vdcl_maps(uint64_t h, uint64_t count, uint64_t width, uint64_t height,
               uint64_t stride, uint64_t bstride, uint64_t fmo)
{
    H264Context *c = vdcl_h(h);
    return vive_avc_decoder_mb_maps((uint8_t *)c->mb2b_xy, count * sizeof(*c->mb2b_xy),
                                    (uint8_t *)c->mb2br_xy, count * sizeof(*c->mb2br_xy),
                                    width, height, stride, bstride, fmo, HAVE_BIGENDIAN);
}

bool vdcl_er(uint64_t h, uint64_t mb, uint64_t w, uint64_t height, uint64_t stride,
             uint64_t b8, uint64_t quarter)
{
    H264Context *c = vdcl_h(h);
    ERContext *er = &c->er;
    er->avctx = c->avctx;
    er->opaque = c;
    er->decode_mb = h264_er_decode_mb;
    er->quarter_sample = quarter;
    er->mb_num = mb;
    er->mb_width = w;
    er->mb_height = height;
    er->mb_stride = stride;
    er->b8_stride = b8;
    return true;
}

bool vdcl_dc(uint64_t h, uint64_t y, uint64_t u, uint64_t v)
{
    H264Context *c = vdcl_h(h);
    c->er.dc_val[0] = c->dc_val_base + y;
    c->er.dc_val[1] = c->dc_val_base + u;
    c->er.dc_val[2] = c->dc_val_base + v;
    return true;
}

bool vdcl_er_maps(uint64_t h, uint64_t mb, uint64_t count, uint64_t w,
                  uint64_t height, uint64_t stride)
{
    H264Context *c = vdcl_h(h);
    return vive_avc_decoder_er_maps((uint8_t *)c->er.mb_index2xy,
            (mb + 1) * sizeof(*c->er.mb_index2xy), (uint8_t *)c->dc_val_base,
            count * sizeof(*c->dc_val_base), w, height, stride, HAVE_BIGENDIAN);
}

bool vdcl_init_er(uint64_t h, uint64_t *status)
{
#if CONFIG_ERROR_RESILIENCE
    *status = (uint32_t)ff_er_init(&vdcl_h(h)->er);
#else
    *status = 0;
#endif
    return true;
}

bool vdcl_attach_er(uint64_t h, uint64_t s) { vdcl_sl(s)->er = &vdcl_h(h)->er; return true; }

bool vdcl_seed(uint64_t h, uint64_t av, uint64_t absent, uint64_t initial,
               uint64_t recovered, uint64_t next)
{
    H264Context *c = vdcl_h(h);
    AVCodecContext *a = vdcl_av(av);
    c->avctx = a;
    c->width_from_caller = a->width;
    c->height_from_caller = a->height;
    c->workaround_bugs = a->workaround_bugs;
    c->flags = a->flags;
    c->cur_chroma_format_idc = c->recovery_frame = c->poc.prev_frame_num = (int32_t)absent;
    c->sei.common.frame_packing.arrangement_cancel_flag = (int32_t)absent;
    c->sei.common.unregistered.x264_build = (int32_t)absent;
    c->poc.prev_poc_msb = (int32_t)initial;
    c->frame_recovered = recovered;
    c->next_outputed_poc = (int32_t)next;
    return true;
}

bool vdcl_sei(uint64_t h) { ff_h264_sei_uninit(&vdcl_h(h)->sei); return true; }

bool vdcl_error_pool(uint64_t h)
{
    H264Context *c = vdcl_h(h);
    c->decode_error_flags_pool = av_refstruct_pool_alloc(sizeof(atomic_int), 0);
    return c->decode_error_flags_pool != NULL;
}

bool vdcl_slice_count(uint64_t h, uint64_t n) { vdcl_h(h)->nb_slice_ctx = n; return true; }

bool vdcl_slices(uint64_t h, uint64_t count)
{
    H264Context *c = vdcl_h(h);
    c->slice_ctx = av_calloc(count, sizeof(*c->slice_ctx));
    return c->slice_ctx != NULL;
}

bool vdcl_attach_decoder(uint64_t sl, uint64_t h) { vdcl_sl(sl)->h264 = vdcl_h(h); return true; }

bool vdcl_picture(uint64_t h, uint64_t kind, uint64_t index, uint64_t *out)
{
    H264Context *c = vdcl_h(h);
    H264Picture *const bases[] = { c->DPB, &c->cur_pic, &c->last_pic_for_ec };
    *out = (uintptr_t)&bases[kind][index];
    return true;
}

static AVFrame **vdcl_frame(uint64_t p, uint64_t grain)
{
    H264Picture *pic = vdcl_pic(p);
    return grain ? &pic->f_grain : &pic->f;
}

bool vdcl_new_frame(uint64_t p, uint64_t grain)
{
    AVFrame **f = vdcl_frame(p, grain);
    *f = av_frame_alloc();
    return *f != NULL;
}

bool vdcl_unref(uint64_t p) { ff_h264_unref_picture(vdcl_pic(p)); return true; }
bool vdcl_free_frame(uint64_t p, uint64_t grain) { av_frame_free(vdcl_frame(p, grain)); return true; }

static AVOnce vdcl_once = AV_ONCE_INIT;
bool vdcl_vlc_once(uint64_t *out)
{
    *out = ff_thread_once(&vdcl_once, ff_h264_decode_init_vlc);
    return true;
}

bool vdcl_log(uint64_t av, uint64_t kind)
{
    static const int levels[] = { AV_LOG_ERROR, AV_LOG_ERROR, AV_LOG_WARNING, AV_LOG_WARNING };
    static const char *const messages[] = {
        "pthread_once has failed.", "Error decoding the extradata\n", "Error decoding the extradata\n",
        "Error resilience with slice threads is enabled. It is unsafe and unsupported and may crash. "
        "Use it at your own risk\n",
    };
    av_log(vdcl_av(av), levels[kind], "%s", messages[kind]);
    return true;
}

bool vdcl_extra_info(uint64_t av, uint64_t *copy, uint64_t *size, uint64_t *data, uint64_t *explode)
{
    AVCodecContext *a = vdcl_av(av);
    *copy = a->internal->is_copy;
    *size = (uint32_t)a->extradata_size;
    *data = a->extradata != NULL;
    *explode = a->err_recognition & AV_EF_EXPLODE;
    return true;
}

bool vdcl_extra(uint64_t av, uint64_t h, uint64_t *out)
{
    AVCodecContext *a = vdcl_av(av);
    H264Context *c = vdcl_h(h);
    *out = (uint32_t)ff_h264_decode_extradata(a->extradata, a->extradata_size, &c->ps,
                                              &c->is_avc, &c->nal_length_size, a->err_recognition, a);
    return true;
}

bool vdcl_reorder(uint64_t h, uint64_t *restricted, uint64_t *current, uint64_t *needed)
{
    H264Context *c = vdcl_h(h);
    const SPS *sps = c->ps.sps;
    *restricted = sps && sps->bitstream_restriction_flag;
    *current = (uint32_t)c->avctx->has_b_frames;
    *needed = sps ? (uint32_t)sps->num_reorder_frames : 0;
    return true;
}

bool vdcl_set_reorder(uint64_t av, uint64_t count) { vdcl_av(av)->has_b_frames = count; return true; }
bool vdcl_flush(uint64_t h) { ff_h264_flush_change(vdcl_h(h)); return true; }
bool vdcl_er_policy(uint64_t h, uint64_t *mode) { *mode = (uint32_t)vdcl_h(h)->enable_er; return true; }
bool vdcl_er_mode(uint64_t h, uint64_t mode) { vdcl_h(h)->enable_er = (int32_t)mode; return true; }
bool vdcl_refs(uint64_t h) { ff_h264_remove_all_refs(vdcl_h(h)); return true; }

bool vdcl_queue(uint64_t h)
{
    H264Context *c = vdcl_h(h);
    memset(c->delayed_pic, 0, sizeof(c->delayed_pic));
    c->cur_pic_ptr = NULL;
    return true;
}

bool vdcl_free_slices(uint64_t h) { av_freep(&vdcl_h(h)->slice_ctx); return true; }
bool vdcl_ps(uint64_t h) { ff_h264_ps_uninit(&vdcl_h(h)->ps); return true; }
bool vdcl_packet(uint64_t h) { ff_h2645_packet_uninit(&vdcl_h(h)->pkt); return true; }

void ff_h264_free_tables(H264Context *h)
{
    vive_avc_decoder_free_tables((uintptr_t)h, h->nb_slice_ctx, CONFIG_ERROR_RESILIENCE);
}

int ff_h264_alloc_tables(H264Context *h)
{
    uint64_t status;
    if (!vive_avc_decoder_alloc_tables((uintptr_t)h, h->mb_width, h->mb_height,
        h->mb_stride, h->b_stride, h->mb_num, h->nb_slice_ctx, CONFIG_ERROR_RESILIENCE,
        FMO, (uint32_t)AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int32_t)status;
}

void ff_h264_slice_context_init(H264Context *h, H264SliceContext *sl)
{
    vive_avc_decoder_slice_context((uintptr_t)h, (uintptr_t)sl, (uint8_t *)sl->ref_cache,
                                   sizeof(sl->ref_cache));
}

static av_cold int h264_decode_init(AVCodecContext *avctx)
{
    H264Context *h = avctx->priv_data;
    uint64_t status;
    if (!vive_avc_decoder_init((uintptr_t)h, (uintptr_t)avctx, (uint8_t *)h->last_pocs,
        sizeof(h->last_pocs), HAVE_BIGENDIAN, avctx->active_thread_type & FF_THREAD_FRAME,
        avctx->active_thread_type & FF_THREAD_SLICE, avctx->thread_count, FF_ARRAY_ELEMS(h->DPB),
        (uint32_t)AVERROR(ENOMEM), (uint32_t)AVERROR_UNKNOWN, &status))
        return AVERROR_BUG;
    return (int32_t)status;
}

static av_cold int h264_decode_end(AVCodecContext *avctx)
{
    H264Context *h = avctx->priv_data;
    return vive_avc_decoder_end((uintptr_t)h, FF_ARRAY_ELEMS(h->DPB), h->nb_slice_ctx,
                                CONFIG_ERROR_RESILIENCE) ? 0 : AVERROR_BUG;
}
