/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <math.h>
#include "vive_bs2b.h"
#include "libavutil/intfloat.h"

bool vbs_pow10(uint64_t exponent, uint64_t *result)
{
    *result = av_double2int(pow(10.0, av_int2double(exponent)));
    return true;
}

bool vbs_pow2(uint64_t exponent, uint64_t *result)
{
    *result = av_double2int(pow(2.0, av_int2double(exponent)));
    return true;
}

bool vbs_log10(uint64_t x, uint64_t *result)
{
    *result = av_double2int(log10(av_int2double(x)));
    return true;
}

bool vbs_exp(uint64_t x, uint64_t *result)
{
    *result = av_double2int(exp(av_int2double(x)));
    return true;
}

static AVFilterLink *vbs_link(uint64_t link) { return (AVFilterLink *)(uintptr_t)link; }
static AVFrame *vbs_frame(uint64_t frame) { return (AVFrame *)(uintptr_t)frame; }

bool vbs_allocate(uint64_t link, uint64_t input, uint64_t *out)
{
    AVFrame *frame = ff_get_audio_buffer(vbs_link(link)->dst->outputs[0], vbs_frame(input)->nb_samples);
    *out = (uintptr_t)frame;
    return frame != NULL;
}

bool vbs_properties(uint64_t input, uint64_t output, uint64_t *code)
{
    *code = av_frame_copy_props(vbs_frame(output), vbs_frame(input));
    return true;
}

bool vbs_filter(uint64_t link, uint64_t input, uint64_t output)
{
    Bs2bContext *s = vbs_link(link)->dst->priv;
    AVFrame *in = vbs_frame(input), *out = vbs_frame(output);
    size_t size = (size_t)in->nb_samples * 2 * av_get_bytes_per_sample(in->format);
    return vive_bauer_pcm(in == out ? NULL : in->extended_data[0], in == out ? 0 : size,
                          s->coefficients, sizeof(s->coefficients), out->extended_data[0], size,
                          s->history, sizeof(s->history), in->format, HAVE_BIGENDIAN);
}

bool vbs_drop(uint64_t raw)
{
    AVFrame *frame = vbs_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vbs_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vbs_link(link)->dst->outputs[0], vbs_frame(raw));
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    Bs2bContext *s = ctx->priv;
    return vive_bauer_profile(s->profile, s->fcut, s->feed, &s->level) ? 0 : AVERROR_BUG;
}

static int config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    Bs2bContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t code;
    if (!vive_bauer_setup(s->coefficients, sizeof(s->coefficients), s->history, sizeof(s->history),
                          s->level, in->sample_rate, s->rate, in->format, HAVE_BIGENDIAN, &code) || code == 1)
        return AVERROR_BUG;
    if (code == 2)
        return AVERROR(ENOSYS);
    s->rate = in->sample_rate;
    return 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    return vive_bauer_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in), AVERROR(ENOMEM), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}
