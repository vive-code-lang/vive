/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "amplitude_adapter.h"

typedef struct {
    AVFilterLink *in, *allocator;
    FFAmplitudePlane process;
} FFAmplitudeJob;

int ff_vive_amplitude_frame(AVFilterLink *input, AVFrame *frame, AVFilterLink *allocator,
                            unsigned planes, FFAmplitudePlane process)
{
    FFAmplitudeJob job = { input, allocator, process };
    uint64_t status;
    if (!vive_amplitude_frame((uintptr_t)&job, (uintptr_t)frame, planes,
                              av_frame_is_writable(frame), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool vamp_allocate(uint64_t handle, uint64_t input, uint64_t *output)
{
    FFAmplitudeJob *job = (FFAmplitudeJob *)(uintptr_t)handle;
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(job->allocator, in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vamp_plane(uint64_t handle, uint64_t input, uint64_t output, uint64_t index)
{
    FFAmplitudeJob *job = (FFAmplitudeJob *)(uintptr_t)handle;
    return job->process(job->in, (AVFrame *)(uintptr_t)input, (AVFrame *)(uintptr_t)output, index);
}

bool vamp_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vamp_send(uint64_t handle, uint64_t raw, uint64_t *status)
{
    FFAmplitudeJob *job = (FFAmplitudeJob *)(uintptr_t)handle;
    *status = ff_filter_frame(job->in->dst->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}
