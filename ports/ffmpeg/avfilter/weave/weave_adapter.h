/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include <vive_weave.h>
#define VIVE_PLANE_ROWS vive_weave_rows_within
#include <vive_filter_planes.h>

typedef struct WeaveFormatJob {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} WeaveFormatJob;

typedef struct WeaveView {
    uint8_t *top;
    uintptr_t low;
    unsigned width, height;
    int stride;
} WeaveView;

typedef struct WeaveJob {
    AVFilterContext *ctx;
    WeaveView views[3][4];
    atomic_int error;
} WeaveJob;

bool ff_vive_weave_formats(uint64_t raw, uint64_t reject, uint64_t *status)
{
    WeaveFormatJob *j = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_set_common_formats2(j->ctx, j->in, j->out, ff_formats_pixdesc_filter(0, reject));
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    WeaveFormatJob j = { ctx, in, out };
    uint64_t status;
    return vive_weave_query((uintptr_t)&j, AV_PIX_FMT_FLAG_PAL, AV_PIX_FMT_FLAG_HWACCEL, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_weave_link(uint64_t raw, uint64_t width, uint64_t height)
{
    AVFilterLink *out = (void *)(uintptr_t)raw;
    out->w = (int)width;
    out->h = (int)height;
    return true;
}

bool ff_vive_weave_rates(uint64_t raw, uint64_t tn, uint64_t td, uint64_t fn, uint64_t fd)
{
    AVFilterLink *out = (void *)(uintptr_t)raw;
    out->time_base = (AVRational){ (int)tn, (int)td };
    ff_filter_link(out)->frame_rate = (AVRational){ (int)fn, (int)fd };
    return true;
}

bool ff_vive_weave_layout(uint64_t raw, uint64_t chroma, uint64_t out_chroma,
                          uint64_t full, uint64_t out_full, uint64_t *status)
{
    AVFilterLink *out = (void *)(uintptr_t)raw, *in = out->src->inputs[0];
    WeaveContext *s = out->src->priv;
    int ret = av_image_fill_linesizes(s->linesize, in->format, in->w);
    *status = (int64_t)ret;
    if (ret < 0)
        return true;
    s->planeheight[1] = s->planeheight[2] = (int)chroma;
    s->outheight[1] = s->outheight[2] = (int)out_chroma;
    s->planeheight[0] = s->planeheight[3] = (int)full;
    s->outheight[0] = s->outheight[3] = (int)out_full;
    s->nb_planes = av_pix_fmt_count_planes(in->format);
    return true;
}

static int config_props_output(AVFilterLink *out)
{
    AVFilterLink *in = out->src->inputs[0];
    WeaveContext *s = out->src->priv;
    AVRational fps = ff_filter_link(in)->frame_rate;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(in->format);
    uint64_t status;
    return vive_weave_config((uintptr_t)out, s->double_weave, in->w, in->h, desc->log2_chroma_h,
                             in->time_base.num, in->time_base.den, fps.num, fps.den, &status) ? (int)status : AVERROR_BUG;
}

bool ff_vive_weave_take(uint64_t raw, uint64_t *frame)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    WeaveContext *s = j->ctx->priv;
    if (!s->prev)
        return false;
    *frame = (uintptr_t)s->prev;
    s->prev = NULL;
    return true;
}

bool ff_vive_weave_save(uint64_t raw, uint64_t frame)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    ((WeaveContext *)j->ctx->priv)->prev = (void *)(uintptr_t)frame;
    return true;
}

bool ff_vive_weave_alloc(uint64_t raw, uint64_t *frame)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    AVFilterLink *out = j->ctx->outputs[0];
    *frame = (uintptr_t)ff_get_video_buffer(out, out->w, out->h);
    return *frame != 0;
}

bool ff_vive_weave_props(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_frame_copy_props((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

static bool plane_view(WeaveView *view, const AVFrame *frame, int plane, unsigned width, unsigned height)
{
    const uintptr_t top = (uintptr_t)frame->data[plane];
    const int stride = frame->linesize[plane];
    const uint64_t pitch = stride < 0 ? -(int64_t)stride : stride;
    const uint64_t span = height ? (height - 1) * pitch : 0;

    if (!top || !width || !height || (height > 1 && pitch < width) ||
        (frame->buf[0] && !ff_vive_plane_owner(frame, plane, width, height, stride)) ||
        (stride < 0 ? span > top : span > UINTPTR_MAX - top))
        return false;
    const uintptr_t low = stride < 0 ? top - span : top;
    if (width > UINTPTR_MAX - (low + span))
        return false;
    *view = (WeaveView){ frame->data[plane], low, width, height, stride };
    return true;
}

bool ff_vive_weave_prepare(uint64_t raw, uint64_t current, uint64_t previous,
                           uint64_t output, uint64_t *planes)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    WeaveContext *s = j->ctx->priv;
    const AVFrame *frames[] = { (void *)(uintptr_t)current, (void *)(uintptr_t)previous, (void *)(uintptr_t)output };
    for (unsigned frame = 0; frame < 3; ++frame)
        for (int i = 0; i < s->nb_planes; ++i)
            if (!plane_view(&j->views[frame][i], frames[frame], i, s->linesize[i],
                            frame == 2 ? s->outheight[i] : s->planeheight[i]))
                return false;
    *planes = s->nb_planes;
    return true;
}

bool ff_vive_weave_view(uint64_t raw, uint64_t frame, uint64_t i,
                        uint64_t *base, uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    const WeaveView *v = &((WeaveJob *)(uintptr_t)raw)->views[frame][i];
    *base = v->low;
    *width = v->width;
    *rows = v->height;
    *pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return true;
}

bool ff_vive_weave_plane(uint64_t raw, uint64_t i, uint64_t *height, uint64_t *outheight)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    *height = j->views[0][i].height;
    *outheight = j->views[2][i].height;
    return true;
}

bool ff_vive_weave_row(uint64_t raw, uint64_t i, uint64_t input, uint64_t row, uint64_t out)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    const WeaveView *s = &j->views[input][i], *d = &j->views[2][i];
    uint64_t copied;
    return vive_weave_copy(s->top + (int64_t)row * s->stride, s->width,
                           d->top + (int64_t)out * d->stride, d->width, &copied);
}

static int weave_slice(AVFilterContext *ctx, void *arg, int worker, int workers)
{
    WeaveJob *j = arg;
    WeaveContext *s = ctx->priv;
    if (!vive_weave_slice((uintptr_t)j, s->nb_planes, s->double_weave, s->first_field,
                          ff_filter_link(ctx->inputs[0])->frame_count_out, worker, workers))
        atomic_store(&j->error, AVERROR_INVALIDDATA);
    return 0;
}

bool ff_vive_weave_execute(uint64_t raw, uint64_t jobs)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    return ff_filter_execute(j->ctx, weave_slice, j, NULL, jobs) >= 0 && !atomic_load(&j->error);
}

bool ff_vive_weave_stamp(uint64_t current, uint64_t previous, uint64_t output,
                         uint64_t *now, uint64_t *before, uint64_t *flags)
{
    *now = ((AVFrame *)(uintptr_t)current)->pts;
    *before = ((AVFrame *)(uintptr_t)previous)->pts;
    *flags = ((AVFrame *)(uintptr_t)output)->flags;
    return true;
}

bool ff_vive_weave_set(uint64_t dst, uint64_t pts, uint64_t flags)
{
    AVFrame *f = (void *)(uintptr_t)dst;
    f->pts = (int64_t)pts;
    f->flags = (int)flags;
    return true;
}

bool ff_vive_weave_free(uint64_t raw)
{
    AVFrame *f = (void *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}

bool ff_vive_weave_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    WeaveJob *j = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_filter_frame(j->ctx->outputs[0], (void *)(uintptr_t)frame);
    return true;
}

static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    WeaveJob j = { .ctx = in->dst };
    WeaveContext *s = j.ctx->priv;
    uint64_t status;
    return vive_weave_frame((uintptr_t)&j, (uintptr_t)frame, s->double_weave, s->first_field,
                            s->planeheight[1], ff_filter_get_nb_threads(j.ctx),
                            AV_FRAME_FLAG_INTERLACED, AV_FRAME_FLAG_TOP_FIELD_FIRST,
                            (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    WeaveJob j = { .ctx = ctx };
    vive_weave_uninit((uintptr_t)&j);
}
