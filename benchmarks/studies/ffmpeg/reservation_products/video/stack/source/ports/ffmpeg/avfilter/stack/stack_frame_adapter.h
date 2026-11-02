/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_stack.h"
#define VIVE_PLANE_ROWS vive_stack_rows_within
#include "vive_filter_view.h"
#include "libavutil/thread.h"
#include <stdatomic.h>

typedef struct StackFrameJob {
    FFFrameSync *fs;
    AVFrame *out;
    VivePlaneView output[4];
    int prepared[4];
    int serialize;
    AVMutex mutex;
    atomic_int failed;
} StackFrameJob;

static bool output_plane(StackFrameJob *job, AVFrame *out, unsigned p)
{
    if (job->prepared[p])
        return true;
    const ptrdiff_t unit[4] = {1, 1, 1, 1};
    size_t rows[4];
    const int bytes = av_image_get_linesize(out->format, out->width, p);
    if (bytes < 0 || av_image_fill_plane_sizes(rows, out->format, out->height, unit) < 0)
        return false;
    const StackContext *s = job->fs->opaque;
    size_t width = bytes, height = rows[p];
    /* Chroma rounding at tile boundaries can use part of a padded last row. */
    for (int i = 0; i < s->nb_inputs; i++) {
        const StackItem *item = &s->items[i];
        width = FFMAX(width, (size_t)item->x[p] + item->linesize[p]);
        height = FFMAX(height, (size_t)item->y[p] + item->height[p]);
    }
    if (!ff_vive_project_plane(&job->output[p], out, p, width, height, true))
        return false;
    job->prepared[p] = 1;
    return true;
}

bool ff_vive_stack_view(uint64_t handle, uint64_t raw, uint64_t kind, uint64_t index, uint64_t p,
                        uint64_t *base, uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    StackFrameJob *job = (void *)(uintptr_t)handle;
    const StackContext *s = job->fs->opaque;
    AVFrame *out = (void *)(uintptr_t)raw;
    VivePlaneView view = {0};
    if (kind == 1) {
        const StackItem *item = &s->items[index];
        if (!ff_vive_project_plane(&view, s->frames[index], p, item->linesize[p], item->height[p], false))
            return false;
    } else {
        if (!output_plane(job, out, p))
            return false;
        view = job->output[p];
        if (kind == 2) {
            const StackItem *item = &s->items[index];
            view.top += (ptrdiff_t)item->y[p] * view.stride + item->x[p];
            view.width = item->linesize[p];
            view.rows = item->height[p];
            view.low = (uintptr_t)view.top;
            if (view.stride < 0 && view.rows)
                view.low -= (view.rows - 1) * -(int64_t)view.stride;
        }
    }
    *base = view.low;
    *width = view.width;
    *rows = view.rows;
    *pitch = view.stride < 0 ? -(int64_t)view.stride : view.stride;
    return true;
}

bool ff_vive_stack_acquire(uint64_t job, uint64_t input, uint64_t *status)
{
    FFFrameSync *fs = ((StackFrameJob *)(uintptr_t)job)->fs;
    StackContext *s = fs->opaque;
    *status = (int64_t)ff_framesync_get_frame(fs, input, &s->frames[input], 0);
    return true;
}

bool ff_vive_stack_allocate(uint64_t job, uint64_t *raw)
{
    FFFrameSync *fs = ((StackFrameJob *)(uintptr_t)job)->fs;
    AVFilterLink *link = fs->parent->outputs[0];
    *raw = (uintptr_t)ff_get_video_buffer(link, link->w, link->h);
    return *raw != 0;
}

bool ff_vive_stack_prepare(uint64_t job, uint64_t raw)
{
    FFFrameSync *fs = ((StackFrameJob *)(uintptr_t)job)->fs;
    AVFilterLink *link = fs->parent->outputs[0];
    StackContext *s = fs->opaque;
    AVFrame *out = (void *)(uintptr_t)raw;
    out->pts = av_rescale_q(fs->pts, fs->time_base, link->time_base);
    out->sample_aspect_ratio = link->sample_aspect_ratio;
    if (s->fillcolor_enable)
        ff_fill_rectangle(&s->draw, &s->color, out->data, out->linesize, 0, 0, link->w, link->h);
    return true;
}

bool ff_vive_stack_tile_size(uint64_t handle, uint64_t input, uint64_t p, uint64_t *rows, uint64_t *bulk)
{
    const StackFrameJob *job = (void *)(uintptr_t)handle;
    const StackContext *s = job->fs->opaque;
    const StackItem *item = &s->items[input];
    int stride = s->frames[input]->linesize[p];
    *rows = item->height[p];
    *bulk = stride == job->out->linesize[p] &&
            (stride == item->linesize[p] || -(int64_t)stride == item->linesize[p]);
    return true;
}

bool ff_vive_stack_copy_run(uint64_t handle, uint64_t input, uint64_t p, uint64_t row, uint64_t count)
{
    const StackFrameJob *job = (void *)(uintptr_t)handle;
    const StackContext *s = job->fs->opaque;
    const StackItem *item = &s->items[input];
    const AVFrame *in = s->frames[input];
    AVFrame *out = job->out;
    if (count > 1 && in->linesize[p] < 0)
        row += count - 1;
    size_t bytes = (size_t)item->linesize[p] * count;
    uintptr_t src = (uintptr_t)in->data[p] + (int64_t)row * in->linesize[p];
    uintptr_t dst = (uintptr_t)out->data[p] + (int64_t)(row + item->y[p]) * out->linesize[p] + item->x[p];
    uint64_t copied;
    return vive_stack_copy((const uint8_t *)src, bytes, (uint8_t *)dst, bytes, &copied);
}

static int stack_slice(AVFilterContext *ctx, void *opaque, int worker, int workers)
{
    const StackContext *s = ctx->priv;
    StackFrameJob *job = opaque;
    if (job->serialize)
        ff_mutex_lock(&job->mutex);
    bool ok = vive_stack_slice((uintptr_t)job, worker, workers, s->nb_inputs, s->nb_planes);
    if (job->serialize)
        ff_mutex_unlock(&job->mutex);
    if (!ok)
        atomic_store(&job->failed, 1);
    return ok ? 0 : AVERROR(EINVAL);
}

bool ff_vive_stack_execute(uint64_t job, uint64_t raw, uint64_t jobs)
{
    StackFrameJob *state = (void *)(uintptr_t)job;
    const StackContext *s = state->fs->opaque;
    state->out = (void *)(uintptr_t)raw;
    state->serialize = s->tile_overlap && jobs > 1;
    if (state->serialize && ff_mutex_init(&state->mutex, NULL))
        return false;
    atomic_init(&state->failed, 0);
    ff_filter_execute(state->fs->parent, stack_slice, state, NULL, jobs);
    if (state->serialize)
        ff_mutex_destroy(&state->mutex);
    return !atomic_load(&state->failed);
}

bool ff_vive_stack_release(uint64_t raw)
{
    AVFrame *out = (void *)(uintptr_t)raw;
    av_frame_free(&out);
    return true;
}

bool ff_vive_stack_submit(uint64_t job, uint64_t raw, uint64_t *status)
{
    FFFrameSync *fs = ((StackFrameJob *)(uintptr_t)job)->fs;
    *status = (int64_t)ff_filter_frame(fs->parent->outputs[0], (void *)(uintptr_t)raw);
    return true;
}

static int process_frame(FFFrameSync *fs)
{
    const StackContext *s = fs->opaque;
    StackFrameJob job = { .fs = fs };
    uint64_t status;
    return vive_stack_frame((uintptr_t)&job, s->nb_inputs, s->nb_planes, s->fillcolor_enable,
                            ff_filter_get_nb_threads(fs->parent),
                            (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}

