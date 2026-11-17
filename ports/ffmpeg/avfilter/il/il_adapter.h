/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_il.h"
#define VIVE_PLANE_ROWS vive_il_rows_within
#include "vive_filter_planes.h"

typedef struct IlPlane {
    uint8_t *top;
    uintptr_t low;
    unsigned width, height;
    int stride;
} IlPlane;

typedef struct IlJob {
    AVFilterLink *in;
    AVFrame *frames[2];
    IlPlane planes[2][4];
    int mode[4], swap[4];
} IlJob;

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    uint64_t reject;
    if (!vive_il_reject_formats(AV_PIX_FMT_FLAG_PAL, AV_PIX_FMT_FLAG_HWACCEL, &reject))
        return AVERROR_BUG;
    return ff_set_common_formats2(ctx, in, out, ff_formats_pixdesc_filter(0, reject));
}

static int config_input(AVFilterLink *in)
{
    IlContext *s = in->dst->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(in->format);
    uint64_t chroma;
    int ret = av_image_fill_linesizes(s->linesize, in->format, in->w);
    if (ret < 0)
        return ret;
    if (!vive_il_chroma_height(in->h, desc->log2_chroma_h, &chroma))
        return AVERROR_BUG;
    s->chroma_height = chroma;
    s->nb_planes = av_pix_fmt_count_planes(in->format);
    s->has_alpha = !!(desc->flags & AV_PIX_FMT_FLAG_ALPHA);
    return 0;
}

bool ff_vive_il_allocate(uint64_t raw, uint64_t *frame)
{
    IlJob *job = (void *)(uintptr_t)raw;
    AVFilterLink *out = job->in->dst->outputs[0];
    job->frames[1] = ff_get_video_buffer(out, out->w, out->h);
    *frame = (uintptr_t)job->frames[1];
    return *frame != 0;
}

bool ff_vive_il_properties(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_frame_copy_props((void *)(uintptr_t)dst, (void *)(uintptr_t)src);
    return true;
}

static bool plane_view(IlPlane *view, const AVFrame *frame, int index, unsigned width, unsigned height)
{
    const uintptr_t top = (uintptr_t)frame->data[index];
    const int stride = frame->linesize[index];
    const uint64_t pitch = stride < 0 ? -(int64_t)stride : stride;
    const uint64_t span = height ? (height - 1) * pitch : 0;
    if (!top || !width || !height || (height > 1 && pitch < width) ||
        (frame->buf[0] && !ff_vive_plane_owner(frame, index, width, height, stride)) ||
        (stride < 0 ? span > top : span > UINTPTR_MAX - top))
        return false;
    const uintptr_t low = stride < 0 ? top - span : top;
    if (width > UINTPTR_MAX - (low + span))
        return false;
    *view = (IlPlane){ frame->data[index], low, width, height, stride };
    return true;
}

bool ff_vive_il_project(uint64_t raw, uint64_t index, uint64_t height, uint64_t kind)
{
    IlJob *job = (void *)(uintptr_t)raw;
    const IlContext *s = job->in->dst->priv;
    const int modes[] = { s->luma_mode, s->chroma_mode, s->alpha_mode };
    const int swaps[] = { s->luma_swap, s->chroma_swap, s->alpha_swap };
    job->mode[index] = modes[kind];
    job->swap[index] = swaps[kind];
    return plane_view(&job->planes[0][index], job->frames[0], index, s->linesize[index], height) &&
           plane_view(&job->planes[1][index], job->frames[1], index, s->linesize[index], height);
}

bool ff_vive_il_view(uint64_t raw, uint64_t output, uint64_t plane, uint64_t *base,
                     uint64_t *width, uint64_t *height, uint64_t *pitch)
{
    const IlPlane *v = &((IlJob *)(uintptr_t)raw)->planes[output][plane];
    *base = v->low;
    *width = v->width;
    *height = v->height;
    *pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return true;
}

bool ff_vive_il_plan(uint64_t raw, uint64_t plane, uint64_t *height, uint64_t *mode, uint64_t *swap)
{
    const IlJob *job = (void *)(uintptr_t)raw;
    *height = job->planes[0][plane].height;
    *mode = job->mode[plane];
    *swap = job->swap[plane];
    return true;
}

bool ff_vive_il_copy_row(uint64_t raw, uint64_t plane, uint64_t from, uint64_t to)
{
    const IlJob *job = (void *)(uintptr_t)raw;
    const IlPlane *src = &job->planes[0][plane], *dst = &job->planes[1][plane];
    return vive_il_copy_bytes(src->top + (int64_t)from * src->stride, src->width,
                              dst->top + (int64_t)to * dst->stride, dst->width);
}

bool ff_vive_il_clear_row(uint64_t raw, uint64_t plane, uint64_t to)
{
    const IlPlane *dst = &((IlJob *)(uintptr_t)raw)->planes[1][plane];
    return vive_il_clear_bytes(dst->top + (int64_t)to * dst->stride, dst->width);
}

bool ff_vive_il_free(uint64_t raw)
{
    AVFrame *frame = (void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_il_send(uint64_t raw, uint64_t output, uint64_t *status)
{
    IlJob *job = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_filter_frame(job->in->dst->outputs[0], (void *)(uintptr_t)output);
    return true;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    const IlContext *s = in->dst->priv;
    IlJob job = { .in = in, .frames = { frame, NULL } };
    uint64_t status;
    return vive_il_frame((uintptr_t)&job, (uintptr_t)frame, s->nb_planes, s->has_alpha, in->h,
                         s->chroma_height, (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_BUG;
}
