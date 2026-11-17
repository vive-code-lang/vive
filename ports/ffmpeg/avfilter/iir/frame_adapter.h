/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>

typedef struct IirJob {
    AVFrame *in, *out;
    atomic_bool failed;
} IirJob;

static int filter_channel(AVFilterContext *ctx, void *arg, int channel, int jobs)
{
    IirJob *job = arg;
    if (!aiir_samples(ctx, job->in, job->out, channel))
        atomic_store(&job->failed, true);
    return 0;
}

bool vai_execute(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    IirJob job = { .in = (AVFrame *)(uintptr_t)input, .out = (AVFrame *)(uintptr_t)output };
    atomic_init(&job.failed, false);
    ff_filter_execute(link->dst, filter_channel, &job, NULL, link->ch_layout.nb_channels);
    return !atomic_load(&job.failed);
}

bool vai_render(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    return vive_iir_render(raw, input, output, link->ch_layout.nb_channels);
}

bool vai_take_clips(uint64_t raw, uint64_t channel, uint64_t *clipped)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->dst->priv;
    *clipped = s->iir[channel].clippings;
    s->iir[channel].clippings = 0;
    return true;
}

bool vai_clips(uint64_t raw, uint64_t channel, uint64_t count)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    av_log(link->dst, AV_LOG_WARNING, "Channel %d clipping %d times. Please reduce gain.\n",
           (int)channel, (int)count);
    return true;
}

bool vai_output(uint64_t raw, uint64_t input, uint64_t *output)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(link->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vai_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vai_times(uint64_t raw, uint64_t frame, uint64_t *old, uint64_t *current)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->dst->priv;
    *old = s->video->pts;
    *current = av_rescale_q(((AVFrame *)(uintptr_t)frame)->pts, link->time_base,
                            link->dst->outputs[1]->time_base);
    return true;
}

bool vai_send_image(uint64_t raw, uint64_t pts, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->dst->priv;
    AVFrame *clone;
    s->video->pts = pts;
    clone = av_frame_clone(s->video);
    *status = clone ? ff_filter_frame(link->dst->outputs[1], clone) : AVERROR(ENOMEM);
    return true;
}

bool vai_send_audio(uint64_t raw, uint64_t frame, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = ff_filter_frame(link->dst->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vai_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->dst->priv;
    return vive_iir_deliver(raw, frame, s->response, status);
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    AudioIIRContext *s = link->dst->priv;
    uint64_t status;
    return vive_iir_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in),
                          s->process, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
