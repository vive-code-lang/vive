/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_PICTURE_LOCAL
#include VIVE_AVC_PICTURE_LOCAL
#else
#include "vive_avc_picture.h"
#endif

static H264Picture *avcp_pic(uint64_t h) { return (H264Picture *)(uintptr_t)h; }
static H264Context *avcp_ctx(uint64_t h) { return (H264Context *)(uintptr_t)h; }

/* RefStruct accepts the native address of each pointer field. */
#define AVC_REF(f) offsetof(H264Picture, f)
static const size_t avcp_refs[] = {
    AVC_REF(qscale_table_base), AVC_REF(mb_type_base), AVC_REF(pps), AVC_REF(motion_val_base[0]),
    AVC_REF(ref_index[0]), AVC_REF(motion_val_base[1]), AVC_REF(ref_index[1]),
    AVC_REF(hwaccel_picture_private), AVC_REF(decode_error_flags)
};
#undef AVC_REF

typedef uint32_t AVCField[3];
#define AVC_FIELD(target, member) { offsetof(H264Picture, member), offsetof(target, member), \
                                    sizeof(((H264Picture *)0)->member) }
#define AVC_PARAM(f) AVC_FIELD(H264Picture, f)
static const AVCField avcp_parameters[] = {
    AVC_PARAM(qscale_table), AVC_PARAM(mb_type), AVC_PARAM(motion_val),
    AVC_PARAM(field_poc), AVC_PARAM(ref_poc), AVC_PARAM(ref_count),
    AVC_PARAM(poc), AVC_PARAM(frame_num), AVC_PARAM(mmco_reset), AVC_PARAM(long_ref),
    AVC_PARAM(mbaff), AVC_PARAM(field_picture), AVC_PARAM(reference), AVC_PARAM(recovered),
    AVC_PARAM(gray), AVC_PARAM(invalid_gap), AVC_PARAM(sei_recovery_frame_cnt),
    AVC_PARAM(mb_width), AVC_PARAM(mb_height), AVC_PARAM(mb_stride), AVC_PARAM(needs_fg)
};
#undef AVC_PARAM

#if CONFIG_ERROR_RESILIENCE
#define AVC_ER(f) AVC_FIELD(ERPicture, f)
static const AVCField avcp_er_fields[] = {
    AVC_ER(f), AVC_ER(motion_val), AVC_ER(ref_index), AVC_ER(mb_type), AVC_ER(field_picture)
};
#undef AVC_ER
#endif
#undef AVC_FIELD

bool ff_avcp_buffered(uint64_t h, uint64_t *present)
{
    const AVFrame *f = avcp_pic(h)->f;
    *present = f && f->buf[0];
    return true;
}

bool ff_avcp_drop_thread(uint64_t pic)
{
    ff_thread_release_ext_buffer(&avcp_pic(pic)->tf);
    return true;
}

bool ff_avcp_drop_grain(uint64_t pic)
{
    av_frame_unref(avcp_pic(pic)->f_grain);
    return true;
}

bool ff_avcp_drop_member(uint64_t pic, uint64_t role)
{
    av_refstruct_unref((uint8_t *)avcp_pic(pic) + avcp_refs[role]);
    return true;
}

bool ff_avcp_clear(uint64_t handle)
{
    H264Picture *pic = avcp_pic(handle);
    const size_t off = offsetof(H264Picture, f_grain) + sizeof(pic->f_grain);
    return vive_avc_picture_view(NULL, 0, (uint8_t *)pic + off, sizeof(*pic) - off,
                                 NULL, 0, NULL, 0, HAVE_BIGENDIAN, 1, 0);
}

bool ff_avcp_ref_thread(uint64_t target, uint64_t source, uint64_t *result)
{
    H264Picture *dst = avcp_pic(target), *src = avcp_pic(source);
    av_assert0(!dst->f->buf[0]);
    av_assert0(src->f->buf[0]);
    av_assert0(src->tf.f == src->f);
    dst->tf.f = dst->f;
    *result = (uint32_t)ff_thread_ref_frame(&dst->tf, &src->tf);
    return true;
}

bool ff_avcp_replace_thread(uint64_t target, uint64_t source, uint64_t *result)
{
    H264Picture *dst = avcp_pic(target), *src = avcp_pic(source);
    av_assert0(src->tf.f == src->f);
    dst->tf.f = dst->f;
    *result = (uint32_t)ff_thread_replace_frame(&dst->tf, &src->tf);
    return true;
}

bool ff_avcp_needs_grain(uint64_t pic, uint64_t *value)
{
    *value = avcp_pic(pic)->needs_fg;
    return true;
}

bool ff_avcp_ref_grain(uint64_t target, uint64_t source, uint64_t *result)
{
    *result = (uint32_t)av_frame_ref(avcp_pic(target)->f_grain, avcp_pic(source)->f_grain);
    return true;
}

bool ff_avcp_replace_member(uint64_t target, uint64_t source, uint64_t role)
{
    const size_t offset = avcp_refs[role];
    const void *ref;
    memcpy(&ref, (const uint8_t *)avcp_pic(source) + offset, sizeof(ref));
    av_refstruct_replace((uint8_t *)avcp_pic(target) + offset, ref);
    return true;
}

bool ff_avcp_copy_values(uint64_t target, uint64_t source)
{
    return vive_avc_picture_view((const uint8_t *)avcp_pic(source), sizeof(H264Picture),
                                 (uint8_t *)avcp_pic(target), sizeof(H264Picture),
                                 (const uint8_t *)avcp_parameters, sizeof(avcp_parameters),
                                 NULL, 0, HAVE_BIGENDIAN, 0, 0);
}

bool ff_avcp_start_field(uint64_t ctx, uint64_t *current, uint64_t *threaded, uint64_t *droppable)
{
    H264Context *h = avcp_ctx(ctx);
    h->mb_y = 0;
    *current = (uintptr_t)h->cur_pic_ptr;
    *threaded = h->avctx->active_thread_type & FF_THREAD_FRAME;
    *droppable = h->droppable;
    return true;
}

bool ff_avcp_mark(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)ff_h264_execute_ref_pic_marking(avcp_ctx(ctx));
    return true;
}

bool ff_avcp_prev_poc(uint64_t ctx)
{
    H264POCContext *p = &avcp_ctx(ctx)->poc;
    p->prev_poc_msb = p->poc_msb;
    p->prev_poc_lsb = p->poc_lsb;
    return true;
}

bool ff_avcp_prev_frame(uint64_t ctx)
{
    H264POCContext *p = &avcp_ctx(ctx)->poc;
    p->prev_frame_num_offset = p->frame_num_offset;
    p->prev_frame_num = p->frame_num;
    return true;
}

bool ff_avcp_hardware(uint64_t ctx, uint64_t *present)
{
    *present = avcp_ctx(ctx)->avctx->hwaccel != NULL;
    return true;
}

bool ff_avcp_end_hardware(uint64_t ctx, uint64_t *status)
{
    *status = (uint32_t)FF_HW_SIMPLE_CALL(avcp_ctx(ctx)->avctx, end_frame);
    return true;
}

bool ff_avcp_hardware_error(uint64_t ctx)
{
    av_log(avcp_ctx(ctx)->avctx, AV_LOG_ERROR, "hardware accelerator failed to decode picture\n");
    return true;
}

bool ff_avcp_grain_state(uint64_t ctx, uint64_t pic, uint64_t *needed, uint64_t *field, uint64_t *first)
{
    H264Context *h = avcp_ctx(ctx);
    *needed = avcp_pic(pic)->needs_fg;
    *field = FIELD_PICTURE(h);
    *first = h->first_field;
    return true;
}

bool ff_avcp_grain_data(uint64_t pic, uint64_t *side_data)
{
    *side_data = (uintptr_t)av_frame_get_side_data(avcp_pic(pic)->f, AV_FRAME_DATA_FILM_GRAIN_PARAMS);
    return true;
}

bool ff_avcp_apply_grain(uint64_t pic, uint64_t side_data, uint64_t *status)
{
    H264Picture *p = avcp_pic(pic);
    const AVFrameSideData *sd = (const AVFrameSideData *)(uintptr_t)side_data;
    *status = (uint32_t)ff_h274_apply_film_grain(p->f_grain, p->f, (AVFilmGrainParams *)sd->data);
    return true;
}

bool ff_avcp_grain_error(uint64_t ctx, uint64_t pic, uint64_t status)
{
    av_log(avcp_ctx(ctx)->avctx, AV_LOG_WARNING, "Failed synthesizing film grain, ignoring: %s\n",
           av_err2str((int32_t)status));
    avcp_pic(pic)->needs_fg = 0;
    return true;
}

bool ff_avcp_progress_state(uint64_t ctx, uint64_t *droppable, uint64_t *bottom)
{
    *droppable = avcp_ctx(ctx)->droppable;
    *bottom = avcp_ctx(ctx)->picture_structure == PICT_BOTTOM_FIELD;
    return true;
}

bool ff_avcp_progress(uint64_t pic, uint64_t bottom)
{
    ff_thread_report_progress(&avcp_pic(pic)->tf, INT_MAX, bottom);
    return true;
}

bool ff_avcp_end_field(uint64_t ctx)
{
    emms_c();
    avcp_ctx(ctx)->current_slice = 0;
    return true;
}

void ff_h264_unref_picture(H264Picture *pic)
{
    vive_avc_picture_unref((uintptr_t)pic);
}

int ff_h264_ref_picture(H264Picture *dst, const H264Picture *src)
{
    uint64_t rc;
    return vive_avc_picture_ref((uintptr_t)dst, (uintptr_t)src, 0, &rc) ? (int32_t)rc : AVERROR_BUG;
}

int ff_h264_replace_picture(H264Picture *dst, const H264Picture *src)
{
    uint64_t rc;
    return vive_avc_picture_ref((uintptr_t)dst, (uintptr_t)src, 1, &rc) ? (int32_t)rc : AVERROR_BUG;
}

void ff_h264_set_erpic(ERPicture *dst, const H264Picture *src)
{
#if CONFIG_ERROR_RESILIENCE
    const ThreadFrame *tf = src ? &src->tf : NULL;
    vive_avc_picture_view((const uint8_t *)src, src ? sizeof(*src) : 0, (uint8_t *)dst, sizeof(*dst),
                          (const uint8_t *)avcp_er_fields, sizeof(avcp_er_fields),
                          (const uint8_t *)&tf, sizeof(tf), HAVE_BIGENDIAN, 1, offsetof(ERPicture, tf));
#endif
}

int ff_h264_field_end(H264Context *h, H264SliceContext *sl, int in_setup)
{
    uint64_t rc;
    return vive_avc_picture_field_end((uintptr_t)h, in_setup, (uint32_t)AVERROR_INVALIDDATA, &rc) ?
           (int32_t)rc : AVERROR_BUG;
}
