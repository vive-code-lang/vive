/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <earwax.h>

static AVFilterContext *earwax_context(uint64_t link)
{
    return ((AVFilterLink *)(uintptr_t)link)->dst;
}

static AVFrame *earwax_avframe(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vew_allocate(uint64_t link, uint64_t source, uint64_t *target)
{
    AVFrame *in = earwax_avframe(source);
    AVFrame *out = ff_get_audio_buffer(earwax_context(link)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *target = (uintptr_t)out;
    return true;
}

bool vew_filter(uint64_t link, uint64_t source, uint64_t target)
{
    EarwaxContext *s = earwax_context(link)->priv;
    AVFrame *in = earwax_avframe(source), *out = earwax_avframe(target);
    size_t size = (size_t)in->nb_samples * sizeof(int16_t);
    return vive_earwax_samples(in->data[0], size, in->data[1], size,
                               out->data[0], size, out->data[1], size,
                               s->history, sizeof(s->history), s->head, HAVE_BIGENDIAN, &s->head);
}

bool vew_dispose(uint64_t frame)
{
    AVFrame *f = earwax_avframe(frame);
    av_frame_free(&f);
    return true;
}

bool vew_send(uint64_t link, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(earwax_context(link)->outputs[0], earwax_avframe(frame));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    uint64_t status;
    if (!vive_earwax_frame((uintptr_t)inlink, (uintptr_t)in, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
