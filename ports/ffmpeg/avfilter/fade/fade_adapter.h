/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fade.h"
#include "libavutil/intfloat.h"

/* Use the native math environment for the domain result of an overflowing PCM mix. */
bool vfade_llrint(uint64_t input, uint64_t *raw)
{
    *raw = (uint64_t)llrint(av_int2double(input));
    return true;
}

static AVFilterContext *fade_context(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

static AVFrame *fade_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

/* Borrow the registered AVFrame's planes. Packed samples share one plane. */
static bool fade_render(AVFrame *out, const AVFrame *a, const AVFrame *b,
                        int mode, int64_t first, int64_t direction, int64_t range, int curve,
                        int curve2, double silence, double unity)
{
    static const uint8_t kinds[] = {
        [AV_SAMPLE_FMT_S16] = 0, [AV_SAMPLE_FMT_S32] = 1,
        [AV_SAMPLE_FMT_FLT] = 2, [AV_SAMPLE_FMT_DBL] = 3,
    };
    int planar = av_sample_fmt_is_planar(out->format);
    int planes = planar ? out->ch_layout.nb_channels : 1;
    int lanes = planar ? 1 : out->ch_layout.nb_channels;
    int kind = kinds[av_get_packed_sample_fmt(out->format)];
    size_t size = (size_t)out->nb_samples * lanes * av_get_bytes_per_sample(out->format);
    for (int i = 0; i < planes; i++) {
        if (!vive_fade_row(a == out ? NULL : a->extended_data[i], a == out ? 0 : size,
                           b ? b->extended_data[i] : NULL, b ? size : 0,
                           out->extended_data[i], size, kind, lanes, HAVE_BIGENDIAN,
                           mode, first, direction, range, curve, curve2,
                           av_double2int(silence), av_double2int(unity)))
            return false;
    }
    return true;
}

static int config_output(AVFilterLink *outlink)
{
    AudioFadeContext *s = outlink->src->priv;
    uint64_t count, origin;
    if (!vive_fade_config(outlink->sample_rate, s->duration, s->start_time,
                          s->nb_samples, s->start_sample, &count, &origin))
        return AVERROR_BUG;
    s->nb_samples = count;
    s->start_sample = origin;
    s->duration = s->start_time = 0;
    return 0;
}

bool vfa_free(uint64_t raw)
{
    AVFrame *frame = fade_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vfa_send(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(fade_context(ctx)->outputs[0], fade_frame(raw));
    return true;
}

#if CONFIG_AFADE_FILTER
bool vfa_new(uint64_t ctx, uint64_t input, uint64_t *raw)
{
    AVFrame *in = fade_frame(input);
    AVFrame *out = ff_get_audio_buffer(fade_context(ctx)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vfa_silence(uint64_t output)
{
    AVFrame *out = fade_frame(output);
    av_samples_set_silence(out->extended_data, 0, out->nb_samples, out->ch_layout.nb_channels, out->format);
    return true;
}

bool vfa_render(uint64_t output, uint64_t input, uint64_t mode, uint64_t first,
                uint64_t step, uint64_t range, uint64_t curve, uint64_t silence, uint64_t gain)
{
    return fade_render(fade_frame(output), fade_frame(input), NULL, mode, first,
                       step, range, curve, 0, av_int2double(silence), av_int2double(gain));
}

static av_cold int init(AVFilterContext *ctx)
{
    AudioFadeContext *s = ctx->priv;
    return vive_fade_valid_window(s->start_sample, s->nb_samples) ? 0 : AVERROR(EINVAL);
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    AVFilterContext *ctx = inlink->dst;
    AudioFadeContext *s = ctx->priv;
    uint64_t status;
    if (!vive_fade_frame((uintptr_t)ctx, (uintptr_t)in, av_frame_is_writable(in), in->pts,
                         inlink->time_base.num, inlink->time_base.den, inlink->sample_rate,
                         in->nb_samples, s->start_sample, s->nb_samples, s->type, s->curve,
                         av_double2int(s->silence), av_double2int(s->unity), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
