/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_frame.h>
#include <frame_fields.h>

static inline AVFrame *frame_ptr(uint64_t p) { return (AVFrame *)(uintptr_t)p; }
static inline AVBufferRef *buffer_ptr(uint64_t p) { return (AVBufferRef *)(uintptr_t)p; }
static inline AVFrameSideData *side_ptr(uint64_t p) { return (AVFrameSideData *)(uintptr_t)p; }
static inline uint64_t frame_status(int error) { return (uint64_t)(int64_t)error; }

bool ff_vive_f_shell_new(uint64_t *out)
{
    AVFrame *frame = av_malloc(sizeof(*frame));
    *out = (uintptr_t)frame;
    return frame != NULL;
}
bool ff_vive_f_free_shell(uint64_t f) { av_free(frame_ptr(f)); return true; }
bool ff_vive_f_reset_fields(uint64_t f, uint64_t stamp, uint64_t denominator, uint64_t format, uint64_t color)
{
    AVFrame *frame = frame_ptr(f);
    memset(frame, 0, sizeof(*frame));
    frame->pts = frame->pkt_dts = frame->best_effort_timestamp = (int64_t)stamp;
    frame->time_base.den = frame->sample_aspect_ratio.den = denominator;
    frame->format = (int)format;
    frame->color_primaries = color;
    frame->color_trc = color;
    frame->colorspace = color;
    return true;
}
bool ff_vive_f_slot_load(uint64_t p, uint64_t *out)
{
    void *value;
    memcpy(&value,(void *)(uintptr_t)p,sizeof(value));
    *out = (uintptr_t)value;
    return true;
}
bool ff_vive_f_free_slot(uint64_t p) { av_freep((void *)(uintptr_t)p); return true; }
bool ff_vive_f_shape(uint64_t f, uint64_t *fixed, uint64_t *extra, uint64_t *array)
{
    AVFrame *frame = frame_ptr(f);
    *fixed = FF_ARRAY_ELEMS(frame->buf);
    *extra = frame->nb_extended_buf;
    *array = (uintptr_t)frame->extended_buf;
    return true;
}
bool ff_vive_f_plane_slot(uint64_t f, uint64_t i, uint64_t *out)
{
    AVFrame *frame = frame_ptr(f);
    size_t fixed = FF_ARRAY_ELEMS(frame->buf);
    *out = (uintptr_t)(i < fixed ? &frame->buf[i] : &frame->extended_buf[i-fixed]);
    return true;
}
bool ff_vive_f_hw_slot(uint64_t f, uint64_t *out) { *out=(uintptr_t)&frame_ptr(f)->hw_frames_ctx; return true; }
bool ff_vive_f_opaque_slot(uint64_t f, uint64_t *out) { *out=(uintptr_t)&frame_ptr(f)->opaque_ref; return true; }
bool ff_vive_f_retain(uint64_t ref, uint64_t *out)
{
    AVBufferRef *held = av_buffer_ref(buffer_ptr(ref));
    *out=(uintptr_t)held;
    return held != NULL;
}
bool ff_vive_f_store(uint64_t slot, uint64_t ref) { *(AVBufferRef **)(uintptr_t)slot=buffer_ptr(ref); return true; }
bool ff_vive_f_release(uint64_t ref) { AVBufferRef *r=buffer_ptr(ref); av_buffer_unref(&r); return true; }
bool ff_vive_f_drop_slot(uint64_t slot) { av_buffer_unref((AVBufferRef **)(uintptr_t)slot); return true; }
bool ff_vive_f_replace_slot(uint64_t slot, uint64_t ref, uint64_t *status)
{
    *status=frame_status(av_buffer_replace((AVBufferRef **)(uintptr_t)slot,buffer_ptr(ref)));
    return true;
}
bool ff_vive_f_drop_sides(uint64_t f)
{
    AVFrame *frame=frame_ptr(f);
    av_frame_side_data_free(&frame->side_data,&frame->nb_side_data);
    return true;
}
bool ff_vive_f_drop_meta(uint64_t f) { av_dict_free(&frame_ptr(f)->metadata); return true; }
bool ff_vive_f_drop_private(uint64_t f) { av_refstruct_unref(&frame_ptr(f)->private_ref); return true; }
bool ff_vive_f_drop_layout(uint64_t f) { av_channel_layout_uninit(&frame_ptr(f)->ch_layout); return true; }
bool ff_vive_f_free_extra(uint64_t f) { av_freep(&frame_ptr(f)->extended_buf); return true; }
bool ff_vive_f_clear_count(uint64_t f) { frame_ptr(f)->nb_extended_buf=0; return true; }
bool ff_vive_f_external_data(uint64_t f,uint64_t *out)
{
    AVFrame *frame=frame_ptr(f);
    *out = frame->extended_data != frame->data;
    return true;
}
bool ff_vive_f_free_data(uint64_t f) { av_freep(&frame_ptr(f)->extended_data); return true; }
bool ff_vive_f_set_inline(uint64_t f) { AVFrame *frame=frame_ptr(f); frame->extended_data=frame->data; return true; }
bool ff_vive_f_copy_basic(uint64_t d, uint64_t s)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
#define COPY_FIELD(field) dst->field = src->field;
    FRAME_SHAPE_FIELDS(COPY_FIELD)
#undef COPY_FIELD
    return true;
}
bool ff_vive_f_copy_meta(uint64_t d, uint64_t s)
{
    AVFrame *dst = frame_ptr(d), *src = frame_ptr(s);
#define COPY_FIELD(field) dst->field = src->field;
    FRAME_PROPERTY_FIELDS(COPY_FIELD)
#undef COPY_FIELD
    av_dict_copy(&dst->metadata, src->metadata, 0);

    return true;
}
bool ff_vive_f_side_count(uint64_t src,uint64_t *out) { *out=frame_ptr(src)->nb_side_data; return true; }
bool ff_vive_f_side_info(uint64_t d,uint64_t s,uint64_t i,uint64_t *side,uint64_t *panscan,uint64_t *dw,uint64_t *dh,uint64_t *sw,uint64_t *sh,uint64_t *buf)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
    AVFrameSideData *item=src->side_data[i];
    *side=(uintptr_t)item;
    *panscan=item->type==AV_FRAME_DATA_PANSCAN;
    *dw=frame_status(dst->width); *dh=frame_status(dst->height);
    *sw=frame_status(src->width); *sh=frame_status(src->height);
    *buf=(uintptr_t)item->buf;
    return true;
}
bool ff_vive_f_add_side(uint64_t dst,uint64_t side,uint64_t ref,uint64_t *attached)
{
    AVFrameSideData *item=av_frame_new_side_data_from_buf(frame_ptr(dst),side_ptr(side)->type,buffer_ptr(ref));
    *attached=(uintptr_t)item;
    return item!=NULL;
}
bool ff_vive_f_side_meta(uint64_t dst,uint64_t src)
{
    av_dict_copy(&side_ptr(dst)->metadata,side_ptr(src)->metadata,0);
    return true;
}
bool ff_vive_f_copy_private(uint64_t d,uint64_t s) { av_refstruct_replace(&frame_ptr(d)->private_ref,frame_ptr(s)->private_ref); return true; }
bool ff_vive_f_copy_layout(uint64_t dst,uint64_t src,uint64_t *status)
{
    *status=frame_status(av_channel_layout_copy(&frame_ptr(dst)->ch_layout,&frame_ptr(src)->ch_layout));
    return true;
}
bool ff_vive_f_get_buffer(uint64_t f,uint64_t *status) { *status=frame_status(av_frame_get_buffer(frame_ptr(f),0)); return true; }
bool ff_vive_f_copy_pixels(uint64_t d,uint64_t s,uint64_t *status) { *status=frame_status(av_frame_copy(frame_ptr(d),frame_ptr(s))); return true; }
bool ff_vive_f_has_data(uint64_t f,uint64_t *out)
{
    AVFrame *frame=frame_ptr(f);
    *out=frame->data[0] || frame->data[1] || frame->data[2] || frame->data[3];
    return true;
}
bool ff_vive_f_alloc_extra(uint64_t f,uint64_t count)
{
    AVFrame *frame=frame_ptr(f);
    frame->extended_buf=av_calloc(count,sizeof(*frame->extended_buf));
    if (!frame->extended_buf) return false;
    frame->nb_extended_buf=count;
    return true;
}
bool ff_vive_f_resize_extra(uint64_t f,uint64_t count,uint64_t kept)
{
    AVFrame *frame=frame_ptr(f);
    void *data=av_realloc_array(frame->extended_buf,count,sizeof(*frame->extended_buf));
    if (!data) return false;
    frame->extended_buf=data; frame->nb_extended_buf=count;
    memset(&frame->extended_buf[kept],0,(count-kept)*sizeof(*frame->extended_buf));
    return true;
}
bool ff_vive_f_channel_extent(uint64_t f,uint64_t *count,uint64_t *limit)
{
    AVFrame *frame=frame_ptr(f);
    *count=(uint64_t)(int64_t)frame->ch_layout.nb_channels;
    *limit=SIZE_MAX/sizeof(*frame->extended_data);
    return true;
}
bool ff_vive_f_dup_data(uint64_t d,uint64_t s,uint64_t count)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
    dst->extended_data=av_memdup(src->extended_data,count*sizeof(*dst->extended_data));
    return dst->extended_data != NULL;
}
bool ff_vive_f_copy_views(uint64_t d,uint64_t s)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
    memcpy(dst->data,src->data,sizeof(src->data));
    memcpy(dst->linesize,src->linesize,sizeof(src->linesize));
    return true;
}
bool ff_vive_f_move_fields(uint64_t dst,uint64_t src) { *frame_ptr(dst)=*frame_ptr(src); return true; }
bool ff_vive_f_error(uint64_t kind, uint64_t *status)
{
    static const int errors[] = { AVERROR(ENOMEM), AVERROR(EINVAL), AVERROR(ERANGE), AVERROR_BUG };
    *status = frame_status(errors[kind]);
    return true;
}

AVFrame *av_frame_alloc(void)
{
    uint64_t frame;
    av_assert0(vive_frame_alloc(&frame));
    return frame_ptr(frame);
}
void av_frame_free(AVFrame **frame)
{
    uint64_t ignored;
    av_assert0(vive_frame_free((uintptr_t)frame,&ignored));
}
void av_frame_unref(AVFrame *frame)
{
    uint64_t ignored;
    av_assert0(vive_frame_unref((uintptr_t)frame,&ignored));
}
void av_frame_move_ref(AVFrame *dst,AVFrame *src)
{
    uint64_t ignored;
    av_assert1(dst->width==0 && dst->height==0);
    av_assert1(dst->ch_layout.nb_channels==0 && dst->ch_layout.order==AV_CHANNEL_ORDER_UNSPEC);
    av_assert0(vive_frame_move((uintptr_t)dst,(uintptr_t)src,&ignored));
}
int av_frame_ref(AVFrame *dst,const AVFrame *src)
{
    uint64_t status;
    av_assert1(dst->width==0 && dst->height==0);
    av_assert1(dst->ch_layout.nb_channels==0 && dst->ch_layout.order==AV_CHANNEL_ORDER_UNSPEC);
    av_assert0(vive_frame_ref((uintptr_t)dst,(uintptr_t)src,&status));
    return (int)(int64_t)status;
}
int av_frame_replace(AVFrame *dst,const AVFrame *src)
{
    uint64_t status;
    av_assert0(vive_frame_replace((uintptr_t)dst,(uintptr_t)src,&status));
    return (int)(int64_t)status;
}
AVFrame *av_frame_clone(const AVFrame *src)
{
    uint64_t frame;
    av_assert0(vive_frame_clone((uintptr_t)src,&frame));
    return frame_ptr(frame);
}

#include "storage_vive.h"
#include "access_vive.h"
#include "crop_vive.h"
