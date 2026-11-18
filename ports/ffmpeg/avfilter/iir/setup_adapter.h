/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"

typedef struct IirText {
    AudioIIRContext *s;
    AVFilterContext *ctx;
    char *data;
    size_t size;
} IirText;

bool vai_scan(uint64_t raw, uint64_t first, uint64_t complex, uint64_t *a, uint64_t *b, uint64_t *count)
{
    IirText *text = (IirText *)(uintptr_t)raw;
    double x = 0., y = 0.;
    /* A trailing domain suffix follows both assignments in FFmpeg's format.
       Its match cannot change the number of converted components. */
    int n = complex ? av_sscanf(text->data + first, "%lf %lf", &x, &y)
                    : av_sscanf(text->data + first, "%lf", &x);
    *a = av_double2int(x);
    *b = av_double2int(y);
    *count = n > 0 ? n : 0;
    return true;
}

bool vai_invalid(uint64_t raw, uint64_t first, uint64_t length, uint64_t gain)
{
    IirText *text = (IirText *)(uintptr_t)raw;
    av_log(text->ctx, AV_LOG_ERROR, "Invalid %s supplied: %.*s\n", gain ? "gains" : "coefficients",
           (int)length, text->data + first);
    return true;
}

bool vai_gain(uint64_t raw, uint64_t channel, uint64_t bits)
{
    IirText *text = (IirText *)(uintptr_t)raw;
    text->s->iir[channel].g = av_int2double(bits);
    return true;
}

bool vai_storage(uint64_t raw, uint64_t channel, uint64_t side, uint64_t count, uint64_t stride)
{
    IirText *text = (IirText *)(uintptr_t)raw;
    IIRChannel *c = &text->s->iir[channel];
    c->nb_ab[side] = count;
    c->cache[side] = av_calloc(count + 1, sizeof(double));
    c->ab[side] = av_calloc(count, stride * sizeof(double));
    return c->cache[side] && c->ab[side];
}

bool vai_fill(uint64_t raw, uint64_t channel, uint64_t side, uint64_t start, uint64_t stop,
              uint64_t complex, uint64_t *status)
{
    IirText *text = (IirText *)(uintptr_t)raw;
    IIRChannel *c = &text->s->iir[channel];
    return vive_iir_values((uint8_t *)text->data, text->size, (uint8_t *)c->ab[side],
                           (size_t)c->nb_ab[side] * (1 + complex) * sizeof(double), raw,
                           start, stop, complex, HAVE_BIGENDIAN, AVERROR(EINVAL), status);
}

bool vai_options(uint64_t raw, uint64_t side, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    const char *parameter = side == 2 ? s->g_str : side == 1 ? s->b_str : s->a_str;
    IirText text = { .s = s, .ctx = link->src, .data = av_strdup(parameter) };
    bool ok;
    if (!text.data) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    text.size = strlen(text.data) + 1;
    ok = vive_iir_options((uint8_t *)text.data, text.size, (uintptr_t)&text, s->channels, side,
                          s->format, AVERROR(ENOMEM), AVERROR(EINVAL), status);
    av_free(text.data);
    return ok;
}

static av_cold void uninit(AVFilterContext *ctx);

bool vai_channels(uint64_t raw, uint64_t channels)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    if (s->iir)
        uninit(link->src);
    s->channels = channels;
    s->iir = av_calloc(channels, sizeof(*s->iir));
    return s->iir != NULL;
}

bool vai_bilinear(uint64_t raw, uint64_t channel)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    IIRChannel *c = &s->iir[channel];
    size_t count = FFMAX(c->nb_ab[0], c->nb_ab[1]);
    double *work = av_malloc_array(count, 2 * sizeof(*work));
    bool ok = true;
    if (!work)
        return true; /* Upstream retains the input coefficients on this path. */
    for (int side = 0; side < 2 && ok; side++) {
        size_t bytes = (size_t)c->nb_ab[side] * sizeof(*work);
        memcpy(work, c->ab[side], bytes);
        ok = vive_iir_bilinear((const uint8_t *)work, bytes, (uint8_t *)c->ab[side], bytes,
                               (uint8_t *)(work + count), bytes, HAVE_BIGENDIAN);
    }
    av_free(work);
    return ok;
}

bool vai_set_digital(uint64_t raw)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    s->format = 0;
    return true;
}

bool vai_coordinates(uint64_t raw, uint64_t channel, uint64_t side, uint64_t format)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    IIRChannel *c = &s->iir[channel];
    return vive_iir_coordinates((uint8_t *)c->ab[side], (size_t)c->nb_ab[side] * 2 * sizeof(double),
                                format, HAVE_BIGENDIAN);
}

bool vai_stability(uint64_t raw, uint64_t channel)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    IIRChannel *c = &s->iir[channel];
    uint64_t unstable;
    if (!vive_iir_unstable((uint8_t *)c->ab[0], (size_t)c->nb_ab[0] * 2 * sizeof(double),
                           HAVE_BIGENDIAN, &unstable))
        return false;
    if (unstable)
        av_log(link->src, AV_LOG_WARNING, "pole %d at channel %d is unstable\n", (int)(unstable - 1), (int)channel);
    return true;
}

bool vai_response(uint64_t raw)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AVFilterContext *ctx = link->src;
    AudioIIRContext *s = ctx->priv;
    av_frame_free(&s->video);
    s->video = ff_get_video_buffer(ctx->outputs[1], s->w, s->h);
    if (!s->video)
        return false;
    draw_response(ctx, s->video, ctx->inputs[0]->sample_rate);
    return true;
}

bool vai_message(uint64_t raw, uint64_t kind)
{
    static const char *const messages[] = {
        "transfer function coefficients format is not recommended for too high number of zeros/poles.\n",
        "Direct processing is not recommended for zp coefficients format.\n",
        "Parallel processing is not recommended for fixed-point precisions.\n",
        "Only direct processing is implemented for lattice-ladder function.\n",
        "Serial processing is not implemented for transfer function.\n",
        "Parallel processing is not implemented for transfer function.\n",
        "Number of ladder coefficients must be one more than number of reflection coefficients.\n",
    };
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    av_log(link->src, kind < 3 ? AV_LOG_WARNING : AV_LOG_ERROR, "%s", messages[kind]);
    return true;
}

bool vai_expand(uint64_t raw, uint64_t channels, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = convert_zp2tf(link->src, channels);
    return true;
}

bool vai_factor(uint64_t raw, uint64_t channels, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = decompose_zp2biquads(link->src, channels);
    return true;
}

bool vai_parallel(uint64_t raw, uint64_t channels, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = convert_serial2parallel(link->src, channels);
    return true;
}

bool vai_sizes(uint64_t raw, uint64_t channel, uint64_t *a, uint64_t *b)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    *a = s->iir[channel].nb_ab[0];
    *b = s->iir[channel].nb_ab[1];
    return true;
}

bool vai_scale(uint64_t raw, uint64_t channel)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AudioIIRContext *s = link->src->priv;
    IIRChannel *c = &s->iir[channel];
    if (!vive_iir_scale((uint8_t *)c->ab[0], (size_t)c->nb_ab[0] * sizeof(double),
                        (uint8_t *)c->ab[1], (size_t)c->nb_ab[1] * sizeof(double),
                        av_double2int(c->g), HAVE_BIGENDIAN))
        return false;
    return normalize_coeffs(link->src, channel);
}

static int config_output(AVFilterLink *link)
{
    AVFilterContext *ctx = link->src;
    AudioIIRContext *s = ctx->priv;
    uint64_t status;
    return vive_iir_setup((uintptr_t)link, ctx->inputs[0]->ch_layout.nb_channels, s->format,
                          s->process, s->precision, s->response, AVERROR(ENOMEM), AVERROR(EINVAL),
                          AVERROR_PATCHWELCOME, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
