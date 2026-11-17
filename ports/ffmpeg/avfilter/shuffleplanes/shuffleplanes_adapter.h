/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_shuffleplanes.h"
#define VIVE_PLANE_ROWS vive_shuffle_rows_within
#include "vive_filter_planes.h"

typedef struct ShuffleFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
    AVFilterFormats *list;
} ShuffleFormats;

bool ff_vive_shuffle_desc(uint64_t fmt, uint64_t *flags, uint64_t *planes, uint64_t *x, uint64_t *y)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    if (!desc)
        return false;
    *flags = desc->flags;
    *planes = av_pix_fmt_count_planes(fmt);
    *x = desc->log2_chroma_w;
    *y = desc->log2_chroma_h;
    return true;
}

bool ff_vive_shuffle_append(uint64_t raw, uint64_t fmt, uint64_t *status)
{
    ShuffleFormats *job = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_add_format(&job->list, fmt);
    return true;
}

bool ff_vive_shuffle_formats(uint64_t raw, uint64_t *status)
{
    ShuffleFormats *job = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_set_common_formats2(job->ctx, job->in, job->out, job->list);
    return true;
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const ShufflePlanesContext *s = ctx->priv;
    ShuffleFormats job = { ctx, in, out, NULL };
    uint64_t status;
    return vive_shuffle_query((uintptr_t)&job, s->map[0], s->map[1], s->map[2], s->map[3],
                              AV_PIX_FMT_FLAG_PAL | AV_PIX_FMT_FLAG_HWACCEL, &status) ? (int)status : AVERROR_BUG;
}

static int shuffleplanes_config_input(AVFilterLink *link)
{
    ShufflePlanesContext *s = link->dst->priv;
    uint64_t copy;
    s->planes = av_pix_fmt_count_planes(link->format);
    if (!vive_shuffle_config(s->map[0], s->map[1], s->map[2], s->map[3], s->planes, &copy))
        return AVERROR_BUG;
    s->copy = copy;
    return 0;
}

typedef struct ShuffleSpan { uintptr_t low; uint64_t pitch; } ShuffleSpan;
typedef struct ShuffleJob {
    AVFilterLink *in;
    AVFrame *input, *out;
    uint8_t *staged[4];
    int stride[4], widths[4];
    size_t rows[4];
    ShuffleSpan span[3][4];
} ShuffleJob;

bool ff_vive_shuffle_geometry(uint64_t raw, uint64_t *borrowed)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    const AVFrame *f = job->input;
    const ptrdiff_t unit[4] = { 1, 1, 1, 1 };
    *borrowed = !f->buf[0];
    return av_image_fill_linesizes(job->widths, f->format, f->width) >= 0 &&
           av_image_fill_plane_sizes(job->rows, f->format, f->height, unit) >= 0;
}

bool ff_vive_shuffle_extent(uint64_t raw, uint64_t plane, uint64_t *width, uint64_t *rows)
{
    const ShuffleJob *job = (void *)(uintptr_t)raw;
    *width = job->widths[plane];
    *rows = job->rows[plane];
    return true;
}

static bool project(ShuffleSpan *view, const AVFrame *frame, unsigned plane, size_t width, size_t rows,
                    bool copy)
{
    const uintptr_t top = (uintptr_t)frame->data[plane];
    const int stride = frame->linesize[plane];
    const uint64_t pitch = stride < 0 ? -(int64_t)stride : stride;
    if (!top || !width || !rows || (pitch < width && (copy || !frame->buf[0])) ||
        (frame->buf[0] && !ff_vive_plane_owner(frame, plane, width, rows, stride)))
        return false;
    const uint64_t span = (rows - 1) * pitch;
    if (stride < 0 ? top < span : UINTPTR_MAX - top < span)
        return false;
    view->low = stride < 0 ? top - span : top;
    view->pitch = pitch;
    return width <= UINTPTR_MAX - (view->low + span);
}

bool ff_vive_shuffle_original(uint64_t raw, uint64_t plane)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    return project(&job->span[2][plane], job->input, plane, job->widths[plane], job->rows[plane], false);
}

bool ff_vive_shuffle_stage(uint64_t raw, uint64_t to, uint64_t from, uint64_t copy)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    job->staged[to] = job->input->data[from];
    job->stride[to] = job->input->linesize[from];
    return project(&job->span[0][to], job->input, from, job->widths[to], job->rows[to], copy);
}

bool ff_vive_shuffle_install(uint64_t raw)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    /* The original buf[], extended_buf[] and read-only flags own these views. */
    memcpy(job->input->data, job->staged, sizeof(job->staged));
    memcpy(job->input->linesize, job->stride, sizeof(job->stride));
    return true;
}

bool ff_vive_shuffle_alloc(uint64_t raw, uint64_t *out)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    job->out = ff_get_video_buffer(job->in->dst->outputs[0], job->input->width, job->input->height);
    *out = (uintptr_t)job->out;
    return job->out != NULL;
}

bool ff_vive_shuffle_output(uint64_t raw, uint64_t plane)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    return project(&job->span[1][plane], job->out, plane, job->widths[plane], job->rows[plane], true);
}

bool ff_vive_shuffle_span(uint64_t raw, uint64_t output, uint64_t plane, uint64_t *low,
                          uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    const ShuffleJob *job = (void *)(uintptr_t)raw;
    *low = job->span[output][plane].low;
    *pitch = job->span[output][plane].pitch;
    *width = job->widths[plane];
    *rows = job->rows[plane];
    return true;
}

bool ff_vive_shuffle_pixels(uint64_t raw, uint64_t *status)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    *status = (int64_t)av_frame_copy(job->out, job->input);
    return true;
}

bool ff_vive_shuffle_props(uint64_t raw, uint64_t *status)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    *status = (int64_t)av_frame_copy_props(job->out, job->input);
    return true;
}

bool ff_vive_shuffle_free(uint64_t raw)
{
    AVFrame *f = (void *)(uintptr_t)raw;
    av_frame_free(&f);
    return true;
}

bool ff_vive_shuffle_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    ShuffleJob *job = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_filter_frame(job->in->dst->outputs[0], (void *)(uintptr_t)frame);
    return true;
}

static int shuffleplanes_filter_frame(AVFilterLink *in, AVFrame *frame)
{
    const ShufflePlanesContext *s = in->dst->priv;
    ShuffleJob job = { .in = in, .input = frame };
    uint64_t status;
    return vive_shuffle_frame((uintptr_t)&job, (uintptr_t)frame, s->map[0], s->map[1], s->map[2], s->map[3],
                              s->planes, s->copy, (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR_INVALIDDATA,
                              &status) ? (int)status : AVERROR_BUG;
}
