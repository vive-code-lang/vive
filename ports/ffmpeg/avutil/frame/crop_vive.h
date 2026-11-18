/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FrameCrop {
    AVFrame *frame;
    const AVPixFmtDescriptor *desc;
    size_t offsets[4];
} FrameCrop;

static inline FrameCrop *crop_ptr(uint64_t job) { return (FrameCrop *)(uintptr_t)job; }
bool ff_vive_frame_crop_box(uint64_t job,uint64_t *w,uint64_t *h,uint64_t *x,uint64_t *r,uint64_t *y,uint64_t *b)
{
    AVFrame *f=crop_ptr(job)->frame;
    *w=frame_status(f->width); *h=frame_status(f->height);
    *x=f->crop_left; *r=f->crop_right; *y=f->crop_top; *b=f->crop_bottom;
    return true;
}
bool ff_vive_frame_crop_format(uint64_t job,uint64_t *known,uint64_t *opaque,uint64_t *pal,uint64_t *xs,
                         uint64_t *ys,uint64_t *components)
{
    FrameCrop *p=crop_ptr(job);
    const AVPixFmtDescriptor *d=p->desc=av_pix_fmt_desc_get(p->frame->format);
    *known=!!d; *opaque=d && (d->flags & (AV_PIX_FMT_FLAG_BITSTREAM | AV_PIX_FMT_FLAG_HWACCEL));
    *pal=d && (d->flags & AV_PIX_FMT_FLAG_PAL); *xs=d?d->log2_chroma_w:0;
    *ys=d?d->log2_chroma_h:0; *components=d?d->nb_components:0;
    return true;
}
bool ff_vive_frame_crop_plane(uint64_t job,uint64_t index,uint64_t *present,uint64_t *stride)
{
    AVFrame *f=crop_ptr(job)->frame;
    *present=!!f->data[index]; *stride=frame_status(f->linesize[index]);
    return true;
}
bool ff_vive_frame_crop_component(uint64_t job,uint64_t index,uint64_t *plane,uint64_t *step)
{
    const AVComponentDescriptor *c=&crop_ptr(job)->desc->comp[index];
    *plane=c->plane; *step=c->step;
    return true;
}
bool ff_vive_frame_crop_save(uint64_t job,uint64_t index,uint64_t offset)
{ crop_ptr(job)->offsets[index]=offset; return true; }
bool ff_vive_frame_crop_shift(uint64_t job,uint64_t index)
{ FrameCrop *p=crop_ptr(job); p->frame->data[index]=(uint8_t *)((uintptr_t)p->frame->data[index] + p->offsets[index]); return true; }
bool ff_vive_frame_crop_left(uint64_t job,uint64_t left)
{ crop_ptr(job)->frame->crop_left=left; return true; }
bool ff_vive_frame_crop_commit(uint64_t job,uint64_t width,uint64_t height,uint64_t left,uint64_t top)
{
    AVFrame *f=crop_ptr(job)->frame;
    f->width=width; f->height=height; f->crop_left=left; f->crop_top=top; f->crop_right=f->crop_bottom=0;
    return true;
}
int av_frame_apply_cropping(AVFrame *frame,int flags)
{
    FrameCrop crop={.frame=frame};
    uint64_t status;
    av_assert0(vive_frame_crop((uintptr_t)&crop,!!(flags & AV_FRAME_CROP_UNALIGNED),SIZE_MAX,&status));
    return (int)(int64_t)status;
}
