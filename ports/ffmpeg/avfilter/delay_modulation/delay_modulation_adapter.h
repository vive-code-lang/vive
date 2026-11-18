/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <delay_modulation.h>
#include "libavfilter/audio.h"
#include "libavfilter/filters.h"

typedef struct DelayFrame {
    AVFilterLink *link;
    AVFrame *in;
    const ViveDelayFrameOps *ops;
} DelayFrame;

bool vde_allocate_frame(uint64_t handle, uint64_t input, uint64_t *raw)
{
    DelayFrame *job = (DelayFrame *)(uintptr_t)handle;
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(job->link->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vde_render_plane(uint64_t handle, uint64_t in, uint64_t out, uint64_t ch,
                      uint64_t phase, uint64_t cursor, uint64_t *next_phase, uint64_t *next_cursor)
{
    DelayFrame *job = (DelayFrame *)(uintptr_t)handle;
    return job->ops->render(job->link, (AVFrame *)(uintptr_t)in, (AVFrame *)(uintptr_t)out,
                            ch, phase, cursor, next_phase, next_cursor);
}

bool vde_commit(uint64_t handle, uint64_t phase, uint64_t cursor)
{
    DelayFrame *job = (DelayFrame *)(uintptr_t)handle;
    job->ops->commit(job->link, job->in, phase, cursor);
    return true;
}

bool vde_free_frame(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vde_send_frame(uint64_t handle, uint64_t raw, uint64_t *status)
{
    DelayFrame *job = (DelayFrame *)(uintptr_t)handle;
    *status = ff_filter_frame(job->link->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

int ff_vive_delay_frame(AVFilterLink *link, AVFrame *in, unsigned planes,
                        uint64_t phase, uint64_t cursor, const ViveDelayFrameOps *ops)
{
    DelayFrame job = { link, in, ops };
    uint64_t status;
    if (!vive_delay_effect_frame((uintptr_t)&job, (uintptr_t)in, av_frame_is_writable(in),
                                 planes, phase, cursor, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
