/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_split.h"

bool ff_vive_split_name(uint64_t index, uint64_t *raw)
{
    *raw = (uintptr_t)av_asprintf("output%u", (unsigned)index);
    return *raw != 0;
}

bool ff_vive_split_append(uint64_t raw, uint64_t name, uint64_t *ret)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    AVFilterPad pad = { .type = ctx->filter->inputs[0].type, .name = (const char *)(uintptr_t)name };
    *ret = (int64_t)ff_append_outpad_free_name(ctx, &pad);
    return true;
}

bool ff_vive_split_status(uint64_t raw, uint64_t i, uint64_t *code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    *code = (int64_t)ff_outlink_get_status(ctx->outputs[i]);
    return true;
}

bool ff_vive_split_backward(uint64_t raw, uint64_t code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    ff_inlink_set_status(ctx->inputs[0], (int)code);
    return true;
}

bool ff_vive_split_take(uint64_t raw, uint64_t *frame, uint64_t *ret)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    AVFrame *input = NULL;
    *ret = (int64_t)ff_inlink_consume_frame(ctx->inputs[0], &input);
    *frame = (uintptr_t)input;
    return true;
}

bool ff_vive_split_clone(uint64_t input, uint64_t *output)
{
    *output = (uintptr_t)av_frame_clone((const AVFrame *)(uintptr_t)input);
    return *output != 0;
}

bool ff_vive_split_send(uint64_t raw, uint64_t i, uint64_t output, uint64_t *ret)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    *ret = (int64_t)ff_filter_frame(ctx->outputs[i], (AVFrame *)(uintptr_t)output);
    return true;
}

bool ff_vive_split_free(uint64_t raw)
{
    AVFrame *frame = (void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_split_ack(uint64_t raw, uint64_t *set, uint64_t *code, uint64_t *pts)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    int status = 0;
    int64_t time = 0;
    *set = ff_inlink_acknowledge_status(ctx->inputs[0], &status, &time);
    *code = (int64_t)status;
    *pts = time;
    return true;
}

bool ff_vive_split_forward(uint64_t raw, uint64_t i, uint64_t code, uint64_t pts)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    ff_outlink_set_status(ctx->outputs[i], (int)code, (int64_t)pts);
    return true;
}

bool ff_vive_split_wanted(uint64_t raw, uint64_t i, uint64_t *yes)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    *yes = ff_outlink_frame_wanted(ctx->outputs[i]);
    return true;
}

bool ff_vive_split_request(uint64_t raw)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    ff_inlink_request_frame(ctx->inputs[0]);
    return true;
}

static int split_init(AVFilterContext *ctx)
{
    const SplitContext *s = ctx->priv;
    uint64_t result;
    return vive_split_init((uintptr_t)ctx, s->nb_outputs, (int64_t)AVERROR(ENOMEM), &result)
         ? (int)result : AVERROR_BUG;
}

static int activate(AVFilterContext *ctx)
{
    uint64_t result;
    return vive_split_activate((uintptr_t)ctx, ctx->nb_outputs, (int64_t)AVERROR_EOF,
                               (int64_t)AVERROR(ENOMEM), (int64_t)FFERROR_NOT_READY, &result)
         ? (int)result : AVERROR_BUG;
}
