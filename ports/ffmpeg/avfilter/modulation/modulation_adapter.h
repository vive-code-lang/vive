/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include "modulation.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"
#include "libavfilter/audio.h"
#include "libavfilter/filters.h"

static AVFilterLink *vmod_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

static AVFrame *vmod_frame(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vmod_allocate_tables(uint64_t link, uint64_t channels, uint64_t waves, uint64_t ring)
{
    ViveModulation *s = vmod_link(link)->dst->priv;
    s->waves = waves;
    s->frames = ring;
    if (ring) {
        s->ring = av_calloc(channels, sizeof(*s->ring));
        if (!s->ring)
            return false;
        s->channels = channels;
        for (size_t ch = 0; ch < channels; ch++) {
            s->ring[ch] = av_calloc(ring, sizeof(double));
            if (!s->ring[ch])
                return false;
        }
    }
    s->wave = av_malloc_array(waves, sizeof(double));
    return s->wave != NULL;
}

bool vmod_fill_table(uint64_t link, uint64_t rate, uint64_t freq, uint64_t depth, uint64_t ring)
{
    ViveModulation *s = vmod_link(link)->dst->priv;
    return vive_modulation_wave((uint8_t *)s->wave, s->waves * sizeof(double), rate,
                                freq, depth, ring, HAVE_BIGENDIAN);
}

bool vmod_allocate_frame(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vmod_frame(input);
    AVFrame *out = ff_get_audio_buffer(vmod_link(link)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vmod_render_plane(uint64_t link, uint64_t input, uint64_t output, uint64_t ch,
                       uint64_t phase, uint64_t cursor, uint64_t *after_wave, uint64_t *after_ring)
{
    AVFrame *in = vmod_frame(input), *out = vmod_frame(output);
    ViveModulation *s = vmod_link(link)->dst->priv;
    const uint8_t *wave = (const uint8_t *)s->wave;
    size_t bytes = (size_t)in->nb_samples * sizeof(double);
    size_t waves = s->waves * sizeof(double);
    const uint8_t *src = input == output ? NULL : in->extended_data[ch];
    uint8_t *dst = out->extended_data[ch];
    if (s->frames)
        return vive_vibrato_row(src, src ? bytes : 0, dst, bytes, wave, waves,
                                (uint8_t *)s->ring[ch], s->frames * sizeof(double),
                                av_double2int(s->depth), phase, cursor, HAVE_BIGENDIAN,
                                after_wave, after_ring);
    bytes *= in->ch_layout.nb_channels;
    *after_ring = 0;
    return vive_tremolo_row(src, src ? bytes : 0, dst, bytes, wave, waves,
                            in->ch_layout.nb_channels, phase, HAVE_BIGENDIAN, after_wave);
}

bool vmod_commit(uint64_t link, uint64_t wave, uint64_t cursor)
{
    ViveModulation *s = vmod_link(link)->dst->priv;
    s->phase = wave;
    s->cursor = cursor;
    return true;
}

bool vmod_free_frame(uint64_t frame)
{
    AVFrame *in = vmod_frame(frame);
    av_frame_free(&in);
    return true;
}

bool vmod_send_frame(uint64_t link, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vmod_link(link)->dst->outputs[0], vmod_frame(frame));
    return true;
}

int ff_vmod_config(AVFilterLink *link, bool delay)
{
    ViveModulation *s = link->dst->priv;
    uint64_t status;
    if (!vive_modulation_config((uintptr_t)link, link->ch_layout.nb_channels, link->sample_rate,
                                av_double2int(s->freq), av_double2int(s->depth), delay,
                                AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

int ff_vmod_frame(AVFilterLink *link, AVFrame *in)
{
    ViveModulation *s = link->dst->priv;
    uint64_t status;
    if (!vive_modulation_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in),
                               s->frames ? in->ch_layout.nb_channels : 1, s->phase, s->cursor,
                               AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

void ff_vmod_uninit(AVFilterContext *ctx)
{
    ViveModulation *s = ctx->priv;
    av_freep(&s->wave);
    for (size_t ch = 0; ch < s->channels; ch++)
        av_freep(&s->ring[ch]);
    av_freep(&s->ring);
}
