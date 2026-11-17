/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_echo.h"
#include "libavutil/intfloat.h"

static AVFilterContext *ve_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AudioEchoContext *ve_state(uint64_t h) { return ve_ctx(h)->priv; }
static AVFrame *ve_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }
static int64_t ve_duration(AVFilterLink *link, int samples)
{
    return av_rescale_q(samples, (AVRational){ 1, link->sample_rate }, link->time_base);
}

bool ve_scan(const uint8_t *token, size_t length, uint64_t *bits)
{
    float f;
    if (av_sscanf((const char *)token, "%f", &f) != 1)
        return false;
    *bits = av_float2int(f);
    return true;
}

bool ve_capacities(uint64_t h, uint64_t *ds, uint64_t *cs)
{
    AudioEchoContext *s = ve_state(h);
    return s->delays && s->decays &&
        vive_echo_slots((uint8_t *)s->delays, strlen(s->delays), ds) &&
        vive_echo_slots((uint8_t *)s->decays, strlen(s->decays), cs);
}

bool ve_reserve_options(uint64_t h, uint64_t ds, uint64_t cs)
{
    AudioEchoContext *s = ve_state(h);
    s->delay = av_realloc_f(s->delay, ds, sizeof(*s->delay));
    s->decay = av_realloc_f(s->decay, cs, sizeof(*s->decay));
    return s->delay && s->decay;
}

bool ve_parse(uint64_t h, uint64_t ds, uint64_t cs, uint64_t *delays, uint64_t *decays)
{
    AudioEchoContext *s = ve_state(h);
    return vive_echo_parse((uint8_t *)s->delays, strlen(s->delays) + 1,
                           (uint8_t *)s->delay, ds * sizeof(*s->delay), HAVE_BIGENDIAN, delays) &&
           vive_echo_parse((uint8_t *)s->decays, strlen(s->decays) + 1,
                           (uint8_t *)s->decay, cs * sizeof(*s->decay), HAVE_BIGENDIAN, decays);
}

bool ve_reserve_offsets(uint64_t h, uint64_t delays)
{
    AudioEchoContext *s = ve_state(h);
    s->nb_echoes = delays;
    s->samples = av_realloc_f(s->samples, delays, sizeof(*s->samples));
    return s->samples != NULL;
}

bool ve_validate(uint64_t h, uint64_t *field, uint64_t *pos)
{
    AudioEchoContext *s = ve_state(h);
    size_t bytes = (size_t)s->nb_echoes * sizeof(float);
    return vive_echo_validate((uint8_t *)s->delay, bytes, (uint8_t *)s->decay, bytes,
                              HAVE_BIGENDIAN, field, pos);
}

bool ve_problem(uint64_t h, uint64_t kind, uint64_t a, uint64_t b)
{
    AVFilterContext *ctx = ve_ctx(h);
    AudioEchoContext *s = ctx->priv;
    switch (kind) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Missing delays and/or decays.\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Number of delays %d differs from number of decays %d.\n", (int)a, (int)b); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "At least one decay & delay must be set.\n"); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "delay[%d]: %f is out of allowed range: (0, 90000]\n", (int)a, s->delay[a]); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "decay[%d]: %f is out of allowed range: (0, 1]\n", (int)a, s->decay[a]); break;
    }
    return true;
}

bool ve_start(uint64_t h)
{
    AudioEchoContext *s = ve_state(h);
    s->next_pts = AV_NOPTS_VALUE;
    av_log(ve_ctx(h), AV_LOG_DEBUG, "nb_echoes:%d\n", s->nb_echoes);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    uint64_t status;
    return vive_echo_init((uintptr_t)ctx, AVERROR(EINVAL), AVERROR(ENOMEM), &status) ?
           (int)(int64_t)status : AVERROR_BUG;
}

static int config_output(AVFilterLink *outlink)
{
    static const uint8_t formats[] = {
        [AV_SAMPLE_FMT_S16P] = 0, [AV_SAMPLE_FMT_S32P] = 1,
        [AV_SAMPLE_FMT_FLTP] = 2, [AV_SAMPLE_FMT_DBLP] = 3,
    };
    AVFilterContext *ctx = outlink->src;
    AudioEchoContext *s = ctx->priv;
    size_t bytes = (size_t)s->nb_echoes * sizeof(float);
    uint64_t maximum, warning;

    if (!vive_echo_config((uint8_t *)s->delay, bytes, (uint8_t *)s->decay, bytes,
                          (uint8_t *)s->samples, bytes, outlink->sample_rate,
                          av_float2int(s->in_gain), av_float2int(s->out_gain), HAVE_BIGENDIAN,
                          &maximum, &warning))
        return AVERROR_BUG;
    s->max_samples = FFMAX(s->max_samples, (int)maximum);
    if (s->max_samples <= 0) {
        av_log(ctx, AV_LOG_ERROR, "Nothing to echo - missing delay samples.\n");
        return AVERROR(EINVAL);
    }
    s->fade_out = s->max_samples;
    if (warning)
        av_log(ctx, AV_LOG_WARNING, "out_gain %f can cause saturation of output\n", s->out_gain);

    s->format = formats[outlink->format];
    if (s->delayptrs)
        av_freep(&s->delayptrs[0]);
    av_freep(&s->delayptrs);
    return av_samples_alloc_array_and_samples(&s->delayptrs, NULL, outlink->ch_layout.nb_channels,
                                              s->max_samples, outlink->format, 0);
}

bool ve_downstream(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(ve_ctx(h)->outputs[0]);
    return true;
}

bool ve_stop(uint64_t h, uint64_t code)
{
    ff_inlink_set_status(ve_ctx(h)->inputs[0], (int)code);
    return true;
}

bool ve_consume(uint64_t h, uint64_t *input, uint64_t *error)
{
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_frame(ve_ctx(h)->inputs[0], &frame);
    if (ret < 0) {
        *error = ret;
        return false;
    }
    *input = (uintptr_t)frame;
    return true;
}

bool ve_ack(uint64_t h, uint64_t *received)
{
    int status;
    int64_t pts;
    *received = ff_inlink_acknowledge_status(ve_ctx(h)->inputs[0], &status, &pts) && status == AVERROR_EOF;
    return true;
}

bool ve_eof(uint64_t h)
{
    ve_state(h)->eof = 1;
    return true;
}

bool ve_finish(uint64_t h)
{
    ff_outlink_set_status(ve_ctx(h)->outputs[0], AVERROR_EOF, ve_state(h)->next_pts);
    return true;
}

bool ve_wanted(uint64_t h, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(ve_ctx(h)->outputs[0]);
    return true;
}

bool ve_request(uint64_t h)
{
    ff_inlink_request_frame(ve_ctx(h)->inputs[0]);
    return true;
}

bool ve_info(uint64_t h, uint64_t raw, uint64_t *writable, uint64_t *pts, uint64_t *duration)
{
    AVFrame *frame = ve_frame(raw);
    *writable = av_frame_is_writable(frame);
    *pts = frame->pts;
    *duration = ve_duration(ve_ctx(h)->inputs[0], frame->nb_samples);
    return true;
}

bool ve_new(uint64_t h, uint64_t input, uint64_t count, uint64_t *raw)
{
    AVFrame *in = ve_frame(input);
    AVFrame *frame = ff_get_audio_buffer(ve_ctx(h)->outputs[0], in ? in->nb_samples : (int)count);
    if (!frame)
        return false;
    if (in)
        av_frame_copy_props(frame, in);
    *raw = (uintptr_t)frame;
    return true;
}

bool ve_silence(uint64_t h, uint64_t raw, uint64_t *duration)
{
    AVFilterLink *out = ve_ctx(h)->outputs[0];
    AVFrame *frame = ve_frame(raw);
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples, out->ch_layout.nb_channels, frame->format);
    *duration = ve_duration(out, frame->nb_samples);
    return true;
}

bool ve_set_tail(uint64_t h, uint64_t remaining)
{
    ve_state(h)->fade_out = remaining;
    return true;
}

bool ve_channel(uint64_t h, uint64_t input, uint64_t output, uint64_t ch, uint64_t *next)
{
    AudioEchoContext *s = ve_state(h);
    AVFrame *in = ve_frame(input), *out = ve_frame(output);
    const size_t width = av_get_bytes_per_sample(in->format);
    const size_t bytes = width * in->nb_samples, taps = (size_t)s->nb_echoes * sizeof(float);
    return vive_echo_row(in == out ? NULL : in->extended_data[ch], in == out ? 0 : bytes,
                         out->extended_data[ch], bytes, s->delayptrs[ch], width * s->max_samples,
                         (uint8_t *)s->samples, taps, (uint8_t *)s->decay, taps, s->format,
                         s->delay_index, s->max_samples, HAVE_BIGENDIAN,
                         av_float2int(s->in_gain), av_float2int(s->out_gain), next);
}

bool ve_set_clock(uint64_t h, uint64_t cursor, uint64_t pts)
{
    AudioEchoContext *s = ve_state(h);
    s->delay_index = cursor;
    s->next_pts = pts;
    return true;
}

bool ve_stamp(uint64_t raw, uint64_t pts)
{
    ve_frame(raw)->pts = pts;
    return true;
}

bool ve_discard(uint64_t raw)
{
    AVFrame *frame = ve_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool ve_send(uint64_t h, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(ve_ctx(h)->outputs[0], ve_frame(raw));
    return true;
}

static int activate(AVFilterContext *ctx)
{
    AudioEchoContext *s = ctx->priv;
    uint64_t status;
    if (!vive_echo_activate((uintptr_t)ctx, s->eof, s->fade_out, ctx->inputs[0]->ch_layout.nb_channels,
                            s->next_pts, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
