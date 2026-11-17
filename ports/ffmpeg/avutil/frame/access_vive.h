/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_f_extended_view(uint64_t f, uint64_t i, uint64_t *address)
{ *address=(uintptr_t)frame_ptr(f)->extended_data[i]; return true; }
bool ff_vive_f_buffer_at(uint64_t f, uint64_t i, uint64_t *ref)
{
    AVFrame *p=frame_ptr(f);
    *ref=(uintptr_t)(i < AV_NUM_DATA_POINTERS ? p->buf[i] : p->extended_buf[i-AV_NUM_DATA_POINTERS]);
    return true;
}
bool ff_vive_f_ref_extent(uint64_t ref, uint64_t *start, uint64_t *size)
{ AVBufferRef *r=buffer_ptr(ref); *start=(uintptr_t)r->data; *size=r->size; return true; }
bool ff_vive_f_buffer_writable(uint64_t ref, uint64_t *yes)
{ *yes=!!av_buffer_is_writable(buffer_ptr(ref)); return true; }
bool ff_vive_f_hardware(uint64_t f, uint64_t *ref)
{ *ref=(uintptr_t)frame_ptr(f)->hw_frames_ctx; return true; }
bool ff_vive_f_transfer_hw(uint64_t d, uint64_t s, uint64_t *code)
{ *code=frame_status(av_hwframe_transfer_data(frame_ptr(d),frame_ptr(s),0)); return true; }
bool ff_vive_f_image_planes(uint64_t f, uint64_t *count)
{ *count=frame_status(av_pix_fmt_count_planes(frame_ptr(f)->format)); return true; }
bool ff_vive_f_image_copy(uint64_t d, uint64_t s)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
    av_image_copy2(dst->data,dst->linesize,src->data,src->linesize,dst->format,src->width,src->height);
    return true;
}
bool ff_vive_f_samples_copy(uint64_t d, uint64_t s)
{
    AVFrame *dst=frame_ptr(d), *src=frame_ptr(s);
    av_samples_copy(dst->extended_data,src->extended_data,0,0,dst->nb_samples,dst->ch_layout.nb_channels,dst->format);
    return true;
}
bool ff_vive_f_layout_compare(uint64_t d, uint64_t s, uint64_t *different)
{ *different=frame_status(av_channel_layout_compare(&frame_ptr(d)->ch_layout,&frame_ptr(s)->ch_layout)); return true; }
bool ff_vive_f_create_side_buffer(uint64_t size, uint64_t *ref)
{ *ref=(uintptr_t)av_buffer_alloc(size); return true; }
bool ff_vive_f_append_side(uint64_t f, uint64_t kind, uint64_t ref, uint64_t *item)
{
    AVFrame *p=frame_ptr(f);
    *item=(uintptr_t)ff_frame_side_data_add_from_buf(&p->side_data,&p->nb_side_data,kind,buffer_ptr(ref));
    return true;
}
bool ff_vive_f_side_by_kind(uint64_t f, uint64_t kind, uint64_t *item)
{ AVFrame *p=frame_ptr(f); *item=(uintptr_t)av_frame_side_data_get(p->side_data,p->nb_side_data,kind); return true; }
bool ff_vive_f_remove_kind(uint64_t f, uint64_t kind)
{ AVFrame *p=frame_ptr(f); av_frame_side_data_remove(&p->side_data,&p->nb_side_data,kind); return true; }
bool ff_vive_f_deep_side(uint64_t d, uint64_t item, uint64_t *attached)
{
    const AVFrameSideData *src=side_ptr(item);
    AVFrameSideData *dst=av_frame_new_side_data(frame_ptr(d),src->type,src->size);
    uint64_t written;
    if (!dst) return false;
    *attached=(uintptr_t)dst;
    return vive_frame_copy_bytes(src->data,src->size,dst->data,dst->size,&written);
}
bool ff_vive_f_can_write(uint64_t f,uint64_t *yes)
{ *yes=av_frame_is_writable(frame_ptr(f)); return true; }
bool ff_vive_f_get_hw_buffer(uint64_t h,uint64_t f,uint64_t *code)
{ *code=frame_status(av_hwframe_get_buffer(buffer_ptr(h),frame_ptr(f),0)); return true; }
bool ff_vive_f_copy_props(uint64_t d,uint64_t s,uint64_t *code)
{ *code=frame_status(av_frame_copy_props(frame_ptr(d),frame_ptr(s))); return true; }

int av_frame_copy_props(AVFrame *dst,const AVFrame *src)
{ uint64_t code; av_assert0(vive_frame_properties((uintptr_t)dst,(uintptr_t)src,1,&code)); return (int)(int64_t)code; }
int av_frame_copy(AVFrame *dst,const AVFrame *src)
{ uint64_t code; av_assert0(vive_frame_copy((uintptr_t)dst,(uintptr_t)src,&code)); return (int)(int64_t)code; }
AVBufferRef *av_frame_get_plane_buffer(const AVFrame *f,int plane)
{ uint64_t ref; av_assert0(vive_frame_plane_buffer((uintptr_t)f,frame_status(plane),&ref)); return buffer_ptr(ref); }
int av_frame_is_writable(AVFrame *f)
{ uint64_t value; av_assert0(vive_frame_writable((uintptr_t)f,&value)); return (int)value; }
int av_frame_make_writable(AVFrame *f)
{
    AVFrame temporary = {0};
    uint64_t code;
    av_assert0(vive_frame_make_writable((uintptr_t)f,(uintptr_t)&temporary,&code));
    return (int)(int64_t)code;
}
AVFrameSideData *av_frame_new_side_data_from_buf(AVFrame *f,enum AVFrameSideDataType kind,AVBufferRef *ref)
{ uint64_t item; av_assert0(vive_frame_new_side_ref((uintptr_t)f,kind,(uintptr_t)ref,&item)); return side_ptr(item); }
AVFrameSideData *av_frame_new_side_data(AVFrame *f,enum AVFrameSideDataType kind,size_t size)
{ uint64_t item; av_assert0(vive_frame_new_side((uintptr_t)f,kind,size,&item)); return side_ptr(item); }
AVFrameSideData *av_frame_get_side_data(const AVFrame *f,enum AVFrameSideDataType kind)
{ uint64_t item; av_assert0(vive_frame_side((uintptr_t)f,kind,&item)); return side_ptr(item); }
void av_frame_remove_side_data(AVFrame *f,enum AVFrameSideDataType kind)
{ uint64_t ignored; av_assert0(vive_frame_remove_side((uintptr_t)f,kind,&ignored)); }
