/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "frame_api.h"

static ERPicture *vef_ref(ERContext *s, uint64_t which)
{
    ERPicture *const refs[] = { &s->cur_pic, &s->last_pic, &s->next_pic };
    return refs[which];
}
bool vef_settings(uint64_t h, uint64_t *enabled, uint64_t *low, uint64_t *supported,
                  uint64_t *avc, uint64_t *mpeg2, uint64_t *skip, uint64_t *height,
                  uint64_t *debug, uint64_t *explode, uint64_t *partitioned, uint64_t *filter)
{
    ERContext *s = ver_context(h);
    const AVCodecContext *c = s->avctx;
    *enabled = c->error_concealment; *low = c->lowres; *supported = er_supported(s);
    *avc = c->codec_id == AV_CODEC_ID_H264; *mpeg2 = c->codec_id == AV_CODEC_ID_MPEG2VIDEO;
    *skip = (uint32_t)c->skip_top + (uint32_t)c->skip_bottom; *height = (uint32_t)c->height;
    *debug = c->debug & FF_DEBUG_ER; *explode = c->err_recognition & AV_EF_EXPLODE;
    *partitioned = s->partitioned_frame; *filter = c->error_concealment & FF_EC_DEBLOCK;
    return true;
}
bool vef_picture(uint64_t h, uint64_t kin, uint64_t *present, uint64_t *available,
                 uint64_t *width, uint64_t *height, uint64_t *format, uint64_t *kind)
{
    const AVFrame *f = vef_ref(ver_context(h), kin)->f;
    *present = !!f; *available = f && f->data[0];
    *width = f ? (uint32_t)f->width : 0; *height = f ? (uint32_t)f->height : 0;
    *format = f ? (uint32_t)f->format : 0; *kind = f ? f->pict_type : 0;
    return true;
}
bool vef_missing(uint64_t h, uint64_t *missing)
{
    const ERPicture *p = &ver_context(h)->cur_pic;
    *missing = !p->motion_val[0] || !p->ref_index[0];
    return true;
}
bool vef_allocate(uint64_t h, uint64_t list, uint64_t refs, uint64_t vectors,
                  uint64_t *have_refs, uint64_t *have_mv)
{
    ERContext *s = ver_context(h);
    s->ref_index[list] = av_calloc(refs, 4 * sizeof(uint8_t));
    s->motion_val_base[list] = av_calloc(vectors, sizeof(*s->motion_val_base[list]));
    *have_refs = !!s->ref_index[list]; *have_mv = !!s->motion_val_base[list];
    return true;
}
bool vef_attach(uint64_t h, uint64_t list, uint64_t offset)
{
    ERContext *s = ver_context(h);
    s->cur_pic.ref_index[list] = s->ref_index[list];
    s->cur_pic.motion_val[list] = s->motion_val_base[list] + offset;
    return true;
}
bool vef_release(uint64_t h, uint64_t list)
{
    ERContext *s = ver_context(h);
    av_freep(&s->ref_index[list]);
    av_freep(&s->motion_val_base[list]);
    s->cur_pic.ref_index[list] = NULL; s->cur_pic.motion_val[list] = NULL;
    return true;
}
bool vef_clear(uint64_t h, uint64_t kin)
{
    memset(vef_ref(ver_context(h), kin), 0, sizeof(ERPicture));
    return true;
}
bool vef_status(uint64_t h, uint64_t xy, uint64_t *bits)
{
    *bits = ver_context(h)->error_status_table[xy]; return true;
}
bool vef_log(uint64_t h, uint64_t kind, uint64_t value)
{
    AVCodecContext *c = ver_context(h)->avctx;
    switch (kind) {
    case 0: av_log(c, AV_LOG_DEBUG, "ignoring last missing slice\n"); break;
    case 1: av_log(c, AV_LOG_WARNING, "Cannot use previous picture in error concealment\n"); break;
    case 2: av_log(c, AV_LOG_WARNING, "Cannot use next picture in error concealment\n"); break;
    case 3: av_log(c, AV_LOG_ERROR, "Warning MVs not available\n"); break;
    case 4: av_log(c, AV_LOG_DEBUG, "%2X ", (unsigned)value); break;
    case 5: av_log(c, AV_LOG_DEBUG, "\n"); break;
    }
    return true;
}
bool vef_propagate(uint64_t h, uint64_t mb, uint64_t width, uint64_t cells,
                   uint64_t partitioned, uint64_t explode, uint64_t *dc, uint64_t *ac, uint64_t *mv)
{
    ERContext *s = ver_context(h);
    return vive_er_propagate((const uint8_t *)s->mb_index2xy, mb * sizeof(*s->mb_index2xy),
        s->error_status_table, cells, s->mbskip_table, s->mbskip_table ? cells : 0,
        mb, width, partitioned, explode, HAVE_BIGENDIAN, dc, ac, mv);
}
bool vef_report(uint64_t h, uint64_t dc, uint64_t ac, uint64_t mv)
{
    ERContext *s = ver_context(h);
    av_log(s->avctx, AV_LOG_INFO, "concealing %d DC, %d AC, %d MV errors in %c frame\n",
           (int)dc, (int)ac, (int)mv, av_get_picture_type_char(s->cur_pic.f->pict_type));
    return true;
}
bool vef_damage(uint64_t h, uint64_t flags)
{
    int *dst = flags ? (int *)(uintptr_t)flags : &ver_context(h)->cur_pic.f->decode_error_flags;
    *dst |= FF_DECODE_ERROR_CONCEALMENT_ACTIVE; return true;
}
bool vef_intra(uint64_t h, uint64_t *likely)
{
    *likely = is_intra_more_likely(ver_context(h)); return true;
}
bool vef_classify(uint64_t h, uint64_t mb, uint64_t cells, uint64_t typ, uint64_t none)
{
    ERContext *s = ver_context(h);
    return vive_er_assign_types((const uint8_t *)s->mb_index2xy, mb * sizeof(*s->mb_index2xy),
        s->error_status_table, cells, (uint8_t *)s->cur_pic.mb_type, cells * sizeof(*s->cur_pic.mb_type),
        mb, typ, none, HAVE_BIGENDIAN);
}
bool vef_block(uint64_t h, uint64_t xy, uint64_t *typ, uint64_t *status)
{
    ERContext *s = ver_context(h);
    *typ = s->cur_pic.mb_type[xy]; *status = s->error_status_table[xy]; return true;
}
bool vef_motion(uint64_t h, uint64_t pic, uint64_t list, uint64_t at, uint64_t *x, uint64_t *y)
{
    const int16_t *v = vef_ref(ver_context(h), pic)->motion_val[list][at];
    *x = (uint64_t)(int64_t)v[0]; *y = (uint64_t)(int64_t)v[1]; return true;
}
bool vef_mv(uint64_t h, uint64_t list, uint64_t block, uint64_t x, uint64_t y)
{
    int *v = ver_context(h)->mv[list][block];
    v[0] = (int32_t)x; v[1] = (int32_t)y; return true;
}
bool vef_decode(uint64_t h, uint64_t direction, uint64_t mode, uint64_t x, uint64_t y)
{
    ERContext *s = ver_context(h);
    s->decode_mb(s->opaque, 0, direction, mode, &s->mv, x, y, 0, 0); return true;
}
bool vef_temporal(uint64_t h, uint64_t *pp, uint64_t *pb)
{
    ERContext *s = ver_context(h);
    *pp = s->pp_time; *pb = s->pb_time; return true;
}
bool vef_await(uint64_t h, uint64_t y)
{
    ERContext *s = ver_context(h);
    av_assert0(s->avctx->codec_id != AV_CODEC_ID_H264);
    ff_thread_progress_await(s->next_pic.progress, y); return true;
}
bool vef_guess_mv(uint64_t h) { guess_mv(ver_context(h)); return true; }
bool vef_chroma(uint64_t h, uint64_t *yes)
{
    *yes = !!ver_context(h)->cur_pic.f->data[2]; return true;
}
static uint8_t *vef_pixel(AVFrame *f, unsigned plane, uint64_t x, uint64_t y)
{
    return f->data[plane] + (ptrdiff_t)x + (ptrdiff_t)y * f->linesize[plane];
}
bool vef_average(uint64_t h, uint64_t which, uint64_t x, uint64_t y, uint64_t *value)
{
    AVFrame *f = ver_context(h)->cur_pic.f;
    ptrdiff_t stride = f->linesize[which], last = 7 * stride;
    uint8_t *first = vef_pixel(f, which, x, y);
    ptrdiff_t low = FFMIN(0, last);
    return vive_er_dc_average(first + low, FFMAX(0, last) - low + 8, -low, (uint64_t)stride, value);
}
bool vef_set_dc(uint64_t h, uint64_t plane, uint64_t at, uint64_t value)
{
    ver_context(h)->dc_val[plane][at] = value;
    return true;
}
bool vef_guess_dc(uint64_t h, uint64_t plane, uint64_t w, uint64_t height, uint64_t stride, uint64_t luma)
{
    ERContext *s = ver_context(h);
    guess_dc(s, s->dc_val[plane], w, height, stride, luma);
    return true;
}
bool vef_smooth_dc(uint64_t h, uint64_t w, uint64_t height, uint64_t stride)
{
    filter181(ver_context(h)->dc_val[0], w, height, stride);
    return true;
}
bool vef_paint(uint64_t h, uint64_t x, uint64_t y)
{
    ERContext *s = ver_context(h);
    AVFrame *f = s->cur_pic.f;
    uint8_t *cb = f->data[2] ? vef_pixel(f, 1, x * 8, y * 8) : NULL;
    uint8_t *cr = f->data[2] ? vef_pixel(f, 2, x * 8, y * 8) : NULL;
    put_dc(s, vef_pixel(f, 0, x * 16, y * 16), cb, cr, x, y);
    return true;
}
bool vef_filter(uint64_t h, uint64_t which, uint64_t w, uint64_t height, uint64_t vertical, uint64_t luma)
{
    ERContext *s = ver_context(h);
    AVFrame *f = s->cur_pic.f;
    (vertical ? v_block_filter : h_block_filter)(s, f->data[which], w, height, f->linesize[which], luma);
    return true;
}
bool vef_retire(uint64_t h, uint64_t mb, uint64_t cells, uint64_t is_b)
{
    ERContext *s = ver_context(h);
    return vive_er_retire((const uint8_t *)s->mb_index2xy, mb * sizeof(*s->mb_index2xy),
        s->error_status_table, cells, s->mbskip_table, s->mbskip_table ? cells : 0,
        s->mbintra_table, s->mbintra_table ? cells : 0, mb, is_b, HAVE_BIGENDIAN);
}
void ff_er_frame_end(ERContext *s, int *flags)
{
    vive_er_frame_end((uintptr_t)s, (uintptr_t)flags, s->mb_width, s->mb_height,
                      s->mb_stride, s->b8_stride, s->mb_num);
}
