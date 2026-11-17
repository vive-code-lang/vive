/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CROSSFEED_FRAME_DECLARATIONS_H
#define VIVE_CROSSFEED_FRAME_DECLARATIONS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_crossfeed_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcf_writable(uint64_t);
bool vcf_output_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcf_process_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool vcf_delay_timestamp(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vcf_release(uint64_t);
bool vcf_offer(uint64_t, uint64_t, uint64_t *);
bool vcf_ready(uint64_t);
bool vcf_output_status(uint64_t, uint64_t *);
bool vcf_stop_input(uint64_t, uint64_t);
bool vcf_take_input(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vcf_queued(uint64_t, uint64_t *);
bool vcf_input_status(uint64_t, uint64_t *, uint64_t *);
bool vcf_drain_new(uint64_t, uint64_t, uint64_t *);
bool vcf_publish(uint64_t, uint64_t, uint64_t);
bool vcf_wanted(uint64_t);
bool vcf_request_input(uint64_t);
#endif

#ifdef VIVE_CROSSFEED_FRAME_IMPLEMENTATION
static AVFilterLink *vcf_in(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

static AVFilterLink *vcf_out(uint64_t link)
{
    return vcf_in(link)->dst->outputs[0];
}

static AVFrame *vcf_shell(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

bool vcf_writable(uint64_t source)
{
    return av_frame_is_writable(vcf_shell(source));
}

bool vcf_output_new(uint64_t link, uint64_t source, uint64_t block, uint64_t *target)
{
    AVFrame *in = vcf_shell(source);
    AVFrame *out = ff_get_audio_buffer(vcf_out(link), block ? (int)block : in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *target = (uintptr_t)out;
    return true;
}

bool vcf_delay_timestamp(uint64_t link, uint64_t source, uint64_t target, uint64_t *prior)
{
    CrossfeedContext *s = vcf_in(link)->dst->priv;
    AVFrame *in = vcf_shell(source), *out = vcf_shell(target);
    *prior = out->pts = s->pts;
    out->nb_samples = s->nb_samples;
    s->pts = in->pts;
    s->nb_samples = in->nb_samples;
    return true;
}

bool vcf_release(uint64_t raw)
{
    AVFrame *frame = vcf_shell(raw);
    av_frame_free(&frame);
    return true;
}

bool vcf_offer(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(vcf_out(link), vcf_shell(raw));
    return true;
}

bool vcf_ready(uint64_t link)
{
    ff_filter_set_ready(vcf_in(link)->dst, 10);
    return true;
}

bool vcf_output_status(uint64_t link, uint64_t *code)
{
    *code = (int64_t)ff_outlink_get_status(vcf_out(link));
    return true;
}

bool vcf_stop_input(uint64_t link, uint64_t code)
{
    ff_inlink_set_status(vcf_in(link), (int)(int64_t)code);
    return true;
}

bool vcf_take_input(uint64_t link, uint64_t block, uint64_t *source, uint64_t *why)
{
    AVFrame *frame = NULL;
    int ret = block ? ff_inlink_consume_samples(vcf_in(link), (int)block, (int)block, &frame)
                    : ff_inlink_consume_frame(vcf_in(link), &frame);
    if (ret < 0) {
        *why = (int64_t)ret;
        return false;
    }
    *source = (uintptr_t)frame;
    return true;
}

bool vcf_queued(uint64_t link, uint64_t *samples)
{
    *samples = ff_inlink_queued_samples(vcf_in(link));
    return true;
}

bool vcf_input_status(uint64_t link, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t time;
    if (!ff_inlink_acknowledge_status(vcf_in(link), &status, &time))
        return false;
    *code = (int64_t)status;
    *pts = time;
    return true;
}

bool vcf_drain_new(uint64_t link, uint64_t block, uint64_t *source)
{
    AVFrame *frame = ff_get_audio_buffer(vcf_out(link), (int)block);
    *source = (uintptr_t)frame;
    return frame != NULL;
}

bool vcf_publish(uint64_t link, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vcf_out(link), (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vcf_wanted(uint64_t link)
{
    return ff_outlink_frame_wanted(vcf_out(link));
}

bool vcf_request_input(uint64_t link)
{
    ff_inlink_request_frame(vcf_in(link));
    return true;
}

static int activate(AVFilterContext *ctx)
{
    CrossfeedContext *s = ctx->priv;
    uint64_t status;
    if (!vive_crossfeed_activate((uintptr_t)ctx->inputs[0], s->block_samples, AVERROR(ENOMEM),
                                 FFERROR_NOT_READY, AVERROR_BUG, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
