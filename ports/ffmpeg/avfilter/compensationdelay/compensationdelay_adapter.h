/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <compensationdelay.h>
#include "libavutil/intfloat.h"

static int vcd_update_delay(CompensationDelayContext *s, unsigned rate)
{
    uint64_t delay;
    if (!vive_compensation_samples(s->distance_m, s->distance_cm, s->distance_mm,
                                   s->temp, rate, &delay))
        return AVERROR_BUG;
    s->delay = delay;
    return 0;
}

static int config_input(AVFilterLink *inlink)
{
    CompensationDelayContext *s = inlink->dst->priv;
    uint64_t size;
    int ret = vcd_update_delay(s, inlink->sample_rate);
    if (ret < 0)
        return ret;
    if (!vive_compensation_capacity(inlink->sample_rate, &size))
        return AVERROR_BUG;
    s->buf_size = size;
    s->delay_frame = ff_get_audio_buffer(inlink, s->buf_size);
    return s->delay_frame ? 0 : AVERROR(ENOMEM);
}

static AVFilterLink *vcd_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vcd_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vcd_make_output(uint64_t link, uint64_t input, uint64_t *output)
{
    AVFrame *in = vcd_frame(input);
    AVFrame *out = ff_get_audio_buffer(vcd_link(link)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vcd_channel(uint64_t link, uint64_t input, uint64_t output, uint64_t ch)
{
    CompensationDelayContext *s = vcd_link(link)->dst->priv;
    AVFrame *in = vcd_frame(input);
    size_t bytes = (size_t)in->nb_samples * sizeof(double);
    return vive_compensation_row(in->extended_data[ch], bytes, vcd_frame(output)->extended_data[ch], bytes,
                                 s->delay_frame->extended_data[ch], (size_t)s->buf_size * sizeof(double),
                                 s->w_ptr, s->delay, av_double2int(s->dry), av_double2int(s->wet), HAVE_BIGENDIAN);
}

bool vcd_set_cursor(uint64_t link, uint64_t next)
{
    CompensationDelayContext *s = vcd_link(link)->dst->priv;
    s->w_ptr = next;
    return true;
}

bool vcd_free(uint64_t raw)
{
    AVFrame *frame = vcd_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vcd_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vcd_link(link)->dst->outputs[0], vcd_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    CompensationDelayContext *s = inlink->dst->priv;
    uint64_t status;
    if (!vive_compensation_frame((uintptr_t)inlink, (uintptr_t)in, inlink->ch_layout.nb_channels,
                                 in->nb_samples, s->w_ptr, s->buf_size, inlink->dst->is_disabled,
                                 AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    int ret = ff_filter_process_command(ctx, cmd, args, res, res_len, flags);
    return ret < 0 ? ret : vcd_update_delay(ctx->priv, ctx->outputs[0]->sample_rate);
}
