/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's public frame fields and native graph/format operations. */
#include <vive_swapuv.h>

typedef struct SwapFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterFormats *list;
} SwapFormats;

bool ff_vive_swapuv_desc(uint64_t fmt,uint64_t *raw,uint64_t *flags,uint64_t *count,uint64_t *u,uint64_t *v)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    if (!d)
        return false;
    *raw = (uintptr_t)d;
    *flags = d->flags;
    *count = d->nb_components;
    *u = d->comp[1].depth;
    *v = d->comp[2].depth;
    return true;
}

bool ff_vive_swapuv_component(uint64_t desc,uint64_t i,uint64_t *off,uint64_t *shift,uint64_t *plane)
{
    const AVComponentDescriptor *c = &((const AVPixFmtDescriptor *)(uintptr_t)desc)->comp[i];
    *off = c->offset;
    *shift = c->shift;
    *plane = c->plane;
    return true;
}

bool ff_vive_swapuv_append(uint64_t job,uint64_t fmt,uint64_t *code)
{
    SwapFormats *s = (SwapFormats *)(uintptr_t)job;
    *code = (int64_t)ff_add_format(&s->list, fmt);
    return true;
}

bool ff_vive_swapuv_formats(uint64_t job,uint64_t *code)
{
    SwapFormats *s = (SwapFormats *)(uintptr_t)job;
    *code = (int64_t)ff_set_common_formats2(s->ctx, s->in, s->out, s->list);
    return true;
}

bool ff_vive_swapuv_allocate(uint64_t link,uint64_t w,uint64_t h,uint64_t *raw)
{
    *raw = (uintptr_t)ff_default_get_video_buffer((AVFilterLink *)(uintptr_t)link, w, h);
    return *raw != 0;
}

bool ff_vive_swapuv_read_pair(uint64_t raw,uint64_t left,uint64_t right,uint64_t *a,uint64_t *sa,uint64_t *ba,uint64_t *b,uint64_t *sb,uint64_t *bb)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)raw;
    *a = (uintptr_t)f->data[left];  *sa = (int64_t)f->linesize[left];  *ba = (uintptr_t)f->buf[left];
    *b = (uintptr_t)f->data[right]; *sb = (int64_t)f->linesize[right]; *bb = (uintptr_t)f->buf[right];
    return true;
}

bool ff_vive_swapuv_write_pair(uint64_t raw,uint64_t left,uint64_t right,uint64_t a,uint64_t sa,uint64_t ba,uint64_t b,uint64_t sb,uint64_t bb)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    f->data[left]  = (uint8_t *)(uintptr_t)a; f->linesize[left]  = (int)sa; f->buf[left]  = (AVBufferRef *)(uintptr_t)ba;
    f->data[right] = (uint8_t *)(uintptr_t)b; f->linesize[right] = (int)sb; f->buf[right] = (AVBufferRef *)(uintptr_t)bb;
    return true;
}

bool ff_vive_swapuv_free(uint64_t raw)
{
    AVFrame *f = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}

bool ff_vive_swapuv_send(uint64_t link,uint64_t raw,uint64_t *status)
{
    AVFilterLink *in = (AVFilterLink *)(uintptr_t)link;
    *status = (int64_t)ff_filter_frame(in->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static AVFrame *get_video_buffer(AVFilterLink *link, int w, int h)
{
    uint64_t out;
    return vive_swapuv_buffer((uintptr_t)link, w, h, &out) ? (AVFrame *)(uintptr_t)out : NULL;
}

static int filter_frame(AVFilterLink *link, AVFrame *f)
{
    uint64_t status;
    return vive_swapuv_frame((uintptr_t)link, (uintptr_t)f, (int64_t)AVERROR_BUG, &status) ? (int)status : AVERROR_BUG;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    SwapFormats job = { .ctx = ctx, .in = in, .out = out };
    uint64_t status;
    return vive_swapuv_query((uintptr_t)&job, AV_PIX_FMT_FLAG_BE | AV_PIX_FMT_FLAG_PLANAR | AV_PIX_FMT_FLAG_ALPHA, &status) ? (int)status : AVERROR_BUG;
}
