/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEADPHONE_FRAME_DECLARATIONS_H
#define VIVE_HEADPHONE_FRAME_DECLARATIONS_H
#include <stdbool.h>
#include <stdint.h>

bool vive_headphone_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *);
bool vhp_allocate(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vhp_convolve(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vhp_warn_clipping(uint64_t, uint64_t, uint64_t);
bool vhp_free(uint64_t);
bool vhp_offer(uint64_t, uint64_t, uint64_t *);
bool vhp_output_status(uint64_t, uint64_t *);
bool vhp_stop_input(uint64_t, uint64_t, uint64_t);
bool vhp_ir_finished(uint64_t, uint64_t, uint64_t *);
bool vhp_queued(uint64_t, uint64_t, uint64_t *);
bool vhp_save_length(uint64_t, uint64_t, uint64_t, uint64_t);
bool vhp_available(uint64_t, uint64_t, uint64_t);
bool vhp_finish_ir(uint64_t, uint64_t);
bool vhp_request(uint64_t, uint64_t);
bool vhp_too_long(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vhp_empty_ir(uint64_t, uint64_t, uint64_t *);
bool vhp_finish_collection(uint64_t);
bool vhp_convert(uint64_t, uint64_t *);
bool vhp_take_main(uint64_t, uint64_t *, uint64_t *);
bool vhp_input_status(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vhp_publish(uint64_t, uint64_t, uint64_t);
bool vhp_wanted(uint64_t);
#endif

#ifdef VIVE_HEADPHONE_IMPLEMENTATION
static int headphone_convolute(AVFilterContext *, void *, int, int);
static int headphone_fast_convolute(AVFilterContext *, void *, int, int);
static int convert_coeffs(AVFilterContext *, AVFilterLink *);

static AVFilterContext *vhp_context(uint64_t ctx)
{
    return (AVFilterContext *)(uintptr_t)ctx;
}

static HeadphoneContext *vhp_state(uint64_t ctx)
{
    return vhp_context(ctx)->priv;
}

static AVFrame *vhp_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

bool vhp_allocate(uint64_t ctx, uint64_t source, uint64_t *target, uint64_t *samples, uint64_t *why)
{
    AVFrame *in = vhp_frame(source);
    AVFrame *out = ff_get_audio_buffer(vhp_context(ctx)->outputs[0], in->nb_samples);
    if (!out) {
        *why = (int64_t)AVERROR(ENOMEM);
        return false;
    }
    out->pts = in->pts;
    *target = (uintptr_t)out;
    *samples = out->nb_samples;
    return true;
}

bool vhp_convolve(uint64_t ctx, uint64_t source, uint64_t target,
                  uint64_t *left, uint64_t *right, uint64_t *why)
{
    HeadphoneContext *s = vhp_state(ctx);
    int clipped[2] = { 0 }, result[2] = { 0 };
    ThreadData job = {
        .in = vhp_frame(source), .out = vhp_frame(target), .write = s->write, .ir = s->data_ir,
        .n_clippings = clipped, .ringbuffer = s->ringbuffer, .temp_src = s->temp_src,
        .out_fft = s->out_fft, .in_fft = s->in_fft, .temp_afft = s->temp_afft
    };
    int ret = ff_filter_execute(vhp_context(ctx),
                                s->type == TIME_DOMAIN ? headphone_convolute : headphone_fast_convolute,
                                &job, result, 2);
    if (ret >= 0)
        ret = FFMIN(result[0], result[1]);
    if (ret < 0) {
        *why = (int64_t)ret;
        return false;
    }
    *left = clipped[0];
    *right = clipped[1];
    return true;
}

bool vhp_warn_clipping(uint64_t ctx, uint64_t clipped, uint64_t samples)
{
    av_log(vhp_context(ctx), AV_LOG_WARNING, "%d of %d samples clipped. Please reduce gain.\n",
           (int)clipped, (int)samples);
    return true;
}

bool vhp_free(uint64_t raw)
{
    AVFrame *frame = vhp_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vhp_offer(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = (int64_t)ff_filter_frame(vhp_context(ctx)->outputs[0], vhp_frame(raw));
    return true;
}

bool vhp_output_status(uint64_t ctx, uint64_t *code)
{
    *code = (int64_t)ff_outlink_get_status(vhp_context(ctx)->outputs[0]);
    return true;
}

bool vhp_stop_input(uint64_t ctx, uint64_t pad, uint64_t code)
{
    ff_inlink_set_status(vhp_context(ctx)->inputs[pad], (int)(int64_t)code);
    return true;
}

bool vhp_ir_finished(uint64_t ctx, uint64_t index, uint64_t *done)
{
    *done = vhp_state(ctx)->hrir_in[index].eof;
    return true;
}

bool vhp_queued(uint64_t ctx, uint64_t pad, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vhp_context(ctx)->inputs[pad]);
    return true;
}

bool vhp_save_length(uint64_t ctx, uint64_t index, uint64_t count, uint64_t longest)
{
    HeadphoneContext *s = vhp_state(ctx);
    s->hrir_in[index].ir_len = (int)count;
    s->ir_len = (int)longest;
    return true;
}

bool vhp_available(uint64_t ctx, uint64_t pad, uint64_t needed)
{
    return ff_inlink_check_available_samples(vhp_context(ctx)->inputs[pad], (unsigned)needed) == 1;
}

bool vhp_finish_ir(uint64_t ctx, uint64_t index)
{
    vhp_state(ctx)->hrir_in[index].eof = 1;
    return true;
}

bool vhp_request(uint64_t ctx, uint64_t pad)
{
    ff_inlink_request_frame(vhp_context(ctx)->inputs[pad]);
    return true;
}

bool vhp_too_long(uint64_t ctx, uint64_t count, uint64_t limit, uint64_t *status)
{
    av_log(vhp_context(ctx), AV_LOG_ERROR, "Too big length of IRs: %d > %d.\n", (int)count, (int)limit);
    *status = (int64_t)AVERROR(EINVAL);
    return true;
}

bool vhp_empty_ir(uint64_t ctx, uint64_t index, uint64_t *status)
{
    av_log(vhp_context(ctx), AV_LOG_ERROR, "No samples provided for HRIR stream %d.\n", (int)index);
    *status = (int64_t)AVERROR_INVALIDDATA;
    return true;
}

bool vhp_finish_collection(uint64_t ctx)
{
    vhp_state(ctx)->eof_hrirs = 1;
    return true;
}

bool vhp_convert(uint64_t ctx, uint64_t *why)
{
    AVFilterContext *filter = vhp_context(ctx);
    int ret = convert_coeffs(filter, filter->inputs[0]);
    if (ret < 0) {
        *why = (int64_t)ret;
        return false;
    }
    return true;
}

bool vhp_take_main(uint64_t ctx, uint64_t *source, uint64_t *why)
{
    HeadphoneContext *s = vhp_state(ctx);
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_samples(vhp_context(ctx)->inputs[0], s->size, s->size, &frame);
    if (ret < 0) {
        *why = (int64_t)ret;
        return false;
    }
    *source = (uintptr_t)frame;
    return true;
}

bool vhp_input_status(uint64_t ctx, uint64_t pad, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t time;
    if (!ff_inlink_acknowledge_status(vhp_context(ctx)->inputs[pad], &status, &time))
        return false;
    *code = (int64_t)status;
    *pts = time;
    return true;
}

bool vhp_publish(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vhp_context(ctx)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vhp_wanted(uint64_t ctx)
{
    return ff_outlink_frame_wanted(vhp_context(ctx)->outputs[0]);
}

static int activate(AVFilterContext *ctx)
{
    HeadphoneContext *s = ctx->priv;
    uint64_t status;
    if (!vive_headphone_activate((uintptr_t)ctx, ctx->nb_inputs, s->nb_hrir_inputs, s->eof_hrirs,
                                 s->have_hrirs, s->ir_len, (int64_t)AVERROR_EOF, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
#endif
