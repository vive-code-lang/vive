/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <mask_frames.h>
static int ff_vive_mask_job(AVFilterContext *ctx, void *opaque, int job, int jobs)
{
    ViveMaskEvent *e = opaque;
    uint64_t success;
    AVFilterLink *out = e->sync->parent->outputs[0];
    if (!vive_mask_slice((uintptr_t)e, e->spec->planes, e->spec->mask, job, jobs,
                         out->w, out->h, e->format->log2_chroma_w, e->format->log2_chroma_h,
                         e->spec->depth, &success) || !success)
        atomic_store_explicit(&e->failed,1,memory_order_relaxed);
    return 0;
}

#define EVENT(x) ((ViveMaskEvent *)(uintptr_t)(x))
#define OUTLINK(e) ((e)->link)

bool ff_mask_dimensions(uint64_t ctx,uint64_t i,uint64_t *w,uint64_t *h)
{
    const AVFilterLink *in=OUTLINK(EVENT(ctx))->src->inputs[i]; *w=in->w; *h=in->h; return true;
}
bool ff_mask_size_error(uint64_t ctx,uint64_t i,uint64_t *ret)
{
    AVFilterContext *s=OUTLINK(EVENT(ctx))->src;
    av_log(s,AV_LOG_ERROR,"Input %u size %dx%d differs from the first input %dx%d.\n",(unsigned)i,s->inputs[i]->w,s->inputs[i]->h,s->inputs[0]->w,s->inputs[0]->h);
    *ret=(int64_t)AVERROR(EINVAL); return true;
}
bool ff_mask_start(uint64_t ctx,uint64_t count,uint64_t *ret)
{
    ViveMaskEvent *e=EVENT(ctx); AVFilterLink *out=OUTLINK(e), *in=out->src->inputs[0];
    out->w=in->w; out->h=in->h; out->sample_aspect_ratio=in->sample_aspect_ratio;
    ff_filter_link(out)->frame_rate=ff_filter_link(in)->frame_rate;
    *ret=(int64_t)ff_framesync_init(e->sync,out->src,(unsigned)count); return true;
}
bool ff_mask_input(uint64_t ctx,uint64_t i,uint64_t after)
{
    ViveMaskEvent *e=EVENT(ctx); FFFrameSyncIn *in=&e->sync->in[i];
    in->time_base=OUTLINK(e)->src->inputs[i]->time_base; in->sync=1;in->before=EXT_STOP;in->after=after;return true;
}
bool ff_mask_configured(uint64_t ctx,uint64_t *ret)
{
    ViveMaskEvent *e=EVENT(ctx);AVFilterLink *out=OUTLINK(e);
    e->sync->opaque=out->src->priv;e->sync->on_event=e->process;
    *ret=(int64_t)ff_framesync_configure(e->sync);out->time_base=e->sync->time_base;return true;
}
bool ff_mask_fetch(uint64_t ctx,uint64_t i,uint64_t *ret)
{
    ViveMaskEvent *e=EVENT(ctx);*ret=(int64_t)ff_framesync_get_frame(e->sync,(unsigned)i,&e->frames[i],0);return true;
}
bool ff_mask_output(uint64_t ctx,uint64_t clone,uint64_t *raw)
{
    ViveMaskEvent *e=EVENT(ctx);AVFilterLink *out=e->sync->parent->outputs[0];
    e->out=clone?av_frame_clone(e->frames[0]):ff_get_video_buffer(out,out->w,out->h);*raw=(uintptr_t)e->out;return true;
}
bool ff_mask_properties(uint64_t ctx)
{
    av_frame_copy_props(EVENT(ctx)->out,EVENT(ctx)->frames[0]);return true;
}
bool ff_mask_dispatch(uint64_t ctx,uint64_t jobs,uint64_t *ret)
{
    ViveMaskEvent *e=EVENT(ctx);ff_filter_execute(e->sync->parent,ff_vive_mask_job,e,NULL,jobs);
    *ret=atomic_load_explicit(&e->failed,memory_order_relaxed)?(int64_t)AVERROR_INVALIDDATA:0;return true;
}
bool ff_mask_release(uint64_t raw)
{
    AVFrame *out=(void *)(uintptr_t)raw;av_frame_free(&out);return true;
}
bool ff_mask_publish(uint64_t ctx,uint64_t raw,uint64_t *ret)
{
    FFFrameSync *fs=EVENT(ctx)->sync;AVFilterLink *out=fs->parent->outputs[0];AVFrame *frame=(void *)(uintptr_t)raw;
    frame->pts=av_rescale_q(fs->pts,fs->time_base,out->time_base);*ret=(int64_t)ff_filter_frame(out,frame);return true;
}
bool ff_mask_row(uint64_t ctx,uint64_t p,uint64_t y,uint64_t active,uint64_t size,uint64_t unit,uint64_t maximum,uint64_t *valid)
{
    ViveMaskEvent *e=EVENT(ctx);const struct ViveMaskSpec *s=e->spec;const uint8_t *src[4]={0};
    for(int i=0;i<s->inputs;i++)src[i]=e->frames[i]->data[p]+(ptrdiff_t)y*e->frames[i]->linesize[p];
    uint8_t *dst=e->out->data[p]+(ptrdiff_t)y*e->out->linesize[p];
    *valid=vive_mask_row(src[0],size,src[1],size,src[2],src[2]?size:0,src[3],src[3]?size:0,dst,size,
                         s->kind,active,unit,HAVE_BIGENDIAN,s->option,s->limit,maximum);return true;
}

int ff_vive_mask_config(AVFilterLink *out, FFFrameSync *fs, int (*process)(FFFrameSync *), int count, int after)
{
    ViveMaskEvent event = { .sync=fs, .process=process };
    /* ff_framesync_init assigns parent; pass the context before that call. */
    event.link = out;
    uint64_t status;
    return vive_mask_config((uintptr_t)&event,count,after,&status) ? (int)(int64_t)status : AVERROR_BUG;
}



int ff_vive_mask_event(FFFrameSync *fs, const struct ViveMaskSpec *spec)
{
    AVFilterLink *link = fs->parent->outputs[0];
    const AVPixFmtDescriptor *fmt = av_pix_fmt_desc_get(link->format);
    ViveMaskEvent e = { .sync=fs, .spec=spec, .format=fmt };
    uint64_t status;
    const int height = spec->kind==2 || spec->kind==4 ? link->h : AV_CEIL_RSHIFT(link->h,fmt->log2_chroma_h);
    return vive_mask_frame((uintptr_t)&e,spec->inputs,fs->parent->is_disabled,height,
                           ff_filter_get_nb_threads(fs->parent),(uint64_t)(int64_t)AVERROR(ENOMEM),&status)
         ? (int)(int64_t)status : AVERROR_BUG;
}
