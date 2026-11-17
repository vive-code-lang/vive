/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "expression_audio.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vae_context(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static EvalContext *vae_private(uint64_t raw) { return vae_context(raw)->priv; }
static AVFrame *vae_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

typedef struct ViveExpressionList {
    AVFilterContext *ctx;
    char *tokens;
    bool filter;
} ViveExpressionList;

bool vae_free_expression(uint64_t ctx, uint64_t index)
{
    EvalContext *s = vae_private(ctx);
    av_expr_free(s->expr[index]);
    s->expr[index] = NULL;
    return true;
}
bool vae_free_array(uint64_t ctx)
{
    EvalContext *s = vae_private(ctx);
    av_freep(&s->expr);
    s->nb_channels = 0;
    return true;
}
bool vae_free_state(uint64_t ctx)
{
    EvalContext *s = vae_private(ctx);
    av_freep(&s->channel_values);
    av_channel_layout_uninit(&s->chlayout);
    return true;
}
bool vae_grow(uint64_t ctx, uint64_t *code)
{
    EvalContext *s = vae_private(ctx);
    *code = av_dynarray_add_nofree(&s->expr, &s->nb_channels, NULL);
    return true;
}
bool vae_parse_one(uint64_t host, uint64_t offset, uint64_t *code)
{
    ViveExpressionList *list = (ViveExpressionList *)(uintptr_t)host;
    EvalContext *s = list->ctx->priv;
    *code = av_expr_parse(&s->expr[s->nb_channels - 1], list->tokens + offset, var_names,
                          list->filter ? aeval_func1_names : NULL, list->filter ? aeval_func1 : NULL,
                          NULL, NULL, 0, list->ctx);
    return true;
}
bool vae_message(uint64_t ctx, uint64_t kind, uint64_t first, uint64_t second)
{
    if (kind == 0)
        av_log(vae_context(ctx), AV_LOG_ERROR, "Channels expressions list is empty\n");
    else if (kind == 1)
        av_log(vae_context(ctx), AV_LOG_ERROR,
               "Mismatch between the specified number of channel expressions '%d' and the number of expected output channels '%d' for the specified channel layout\n",
               (int)first, (int)second);
    else
        av_log(vae_context(ctx), AV_LOG_ERROR, "Invalid number of channels '%d' provided\n", (int)first);
    return true;
}
bool vae_expressions(uint64_t ctx, uint64_t expected, uint64_t filter, uint64_t *code)
{
    EvalContext *s = vae_private(ctx);
    ViveExpressionList list = { vae_context(ctx), av_strdup(s->exprs), filter };
    if (!list.tokens) {
        *code = AVERROR(ENOMEM);
        return true;
    }
    bool ok = vive_expression_list((uint8_t *)list.tokens, strlen(list.tokens), (uintptr_t)&list, ctx,
                                   s->nb_channels, expected, AVERROR(EINVAL), code);
    av_free(list.tokens);
    return ok;
}
bool vae_parse_layout(uint64_t ctx, uint64_t *channels, uint64_t *code)
{
    EvalContext *s = vae_private(ctx);
    *code = ff_parse_channel_layout(&s->chlayout, NULL, s->chlayout_str, vae_context(ctx));
    *channels = s->chlayout.nb_channels;
    return true;
}
bool vae_use_input_layout(uint64_t ctx) { vae_private(ctx)->same_chlayout = 1; return true; }
bool vae_default_layout(uint64_t ctx, uint64_t *channels)
{
    EvalContext *s = vae_private(ctx);
    av_channel_layout_default(&s->chlayout, s->nb_channels);
    *channels = s->nb_channels;
    return true;
}
bool vae_parse_rate(uint64_t ctx, uint64_t *code)
{
    EvalContext *s = vae_private(ctx);
    *code = ff_parse_sample_rate(&s->sample_rate, s->sample_rate_str, vae_context(ctx));
    return true;
}
bool vae_reset_index(uint64_t ctx) { vae_private(ctx)->n = 0; return true; }
bool vae_copy_layout(uint64_t ctx, uint64_t *code)
{
    *code = av_channel_layout_copy(&vae_private(ctx)->chlayout, &vae_context(ctx)->inputs[0]->ch_layout);
    return true;
}
bool vae_input_count(uint64_t ctx, uint64_t *channels)
{
    *channels = vae_context(ctx)->inputs[0]->ch_layout.nb_channels;
    return true;
}
bool vae_configure_input(uint64_t ctx, uint64_t *code)
{
    AVFilterContext *c = vae_context(ctx);
    EvalContext *s = c->priv;
    AVFilterLink *in = c->inputs[0], *out = c->outputs[0];
    s->nb_in_channels = in->ch_layout.nb_channels;
    if (!vive_expression_state((uint8_t *)s->var_values, sizeof(s->var_values), in->sample_rate,
                               s->nb_in_channels, out->ch_layout.nb_channels, 1, HAVE_BIGENDIAN))
        return false;
    s->channel_values = av_realloc_f(s->channel_values, s->nb_in_channels, sizeof(*s->channel_values));
    *code = s->channel_values ? 0 : AVERROR(ENOMEM);
    return true;
}

typedef struct ViveExpressionFormats {
    const AVFilterContext *ctx;
    AVFilterFormatsConfig **in, **out;
} ViveExpressionFormats;

bool vae_all_inputs(uint64_t host, uint64_t *code)
{
    ViveExpressionFormats *q = (ViveExpressionFormats *)(uintptr_t)host;
    *code = ff_channel_layouts_ref(ff_all_channel_counts(), &q->in[0]->channel_layouts);
    return true;
}
bool vae_output_layout(uint64_t host, uint64_t *code)
{
    ViveExpressionFormats *q = (ViveExpressionFormats *)(uintptr_t)host;
    const EvalContext *s = q->ctx->priv;
    AVFilterChannelLayouts *layouts = NULL;
    int ret = ff_add_channel_layout(&layouts, &FF_COUNT2LAYOUT(s->nb_channels));
    *code = ret < 0 ? ret : ff_channel_layouts_ref(layouts, &q->out[0]->channel_layouts);
    return true;
}
bool vae_sample_format(uint64_t host, uint64_t *code)
{
    static const enum AVSampleFormat fmts[] = { AV_SAMPLE_FMT_DBLP, AV_SAMPLE_FMT_NONE };
    ViveExpressionFormats *q = (ViveExpressionFormats *)(uintptr_t)host;
    *code = ff_set_sample_formats_from_list2(q->ctx, q->in, q->out, fmts);
    return true;
}
bool vae_declared_layout(uint64_t host, uint64_t *code)
{
    ViveExpressionFormats *q = (ViveExpressionFormats *)(uintptr_t)host;
    const EvalContext *s = q->ctx->priv;
    AVChannelLayout layouts[] = { s->chlayout.nb_channels ? s->chlayout : FF_COUNT2LAYOUT(s->nb_channels), {0} };
    *code = ff_set_common_channel_layouts_from_list2(q->ctx, q->in, q->out, layouts);
    return true;
}
bool vae_sample_rate(uint64_t host, uint64_t *code)
{
    ViveExpressionFormats *q = (ViveExpressionFormats *)(uintptr_t)host;
    const EvalContext *s = q->ctx->priv;
    const int rates[] = { s->sample_rate, -1 };
    *code = ff_set_common_samplerates_from_list2(q->ctx, q->in, q->out, rates);
    return true;
}
static int vae_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out, int filter)
{
    const EvalContext *s = ctx->priv;
    ViveExpressionFormats q = { ctx, in, out };
    uint64_t status;
    return vive_expression_formats((uintptr_t)&q, filter, s->same_chlayout, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *c, AVFilterFormatsConfig **i, AVFilterFormatsConfig **o)
{ return vae_formats(c, i, o, 0); }
static int aeval_query_formats(const AVFilterContext *c, AVFilterFormatsConfig **i, AVFilterFormatsConfig **o)
{ return vae_formats(c, i, o, 1); }

static av_cold int init(AVFilterContext *ctx)
{
    const EvalContext *s = ctx->priv;
    uint64_t status;
    return vive_expression_init((uintptr_t)ctx, s->chlayout_str != NULL,
                                s->chlayout_str && !strcmp(s->chlayout_str, "same"),
                                !strcmp(ctx->filter->name, "aeval"), s->sample_rate_str != NULL,
                                AVERROR(EINVAL), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    const EvalContext *s = ctx->priv;
    vive_expression_cleanup((uintptr_t)ctx, s->nb_channels);
}
static int config_props(AVFilterLink *out)
{
    EvalContext *s = out->src->priv;
    char buf[128];
    out->time_base = (AVRational){1, s->sample_rate};
    out->sample_rate = s->sample_rate;
    if (!vive_expression_state((uint8_t *)s->var_values, sizeof(s->var_values), s->sample_rate,
                               0, out->ch_layout.nb_channels, 0, HAVE_BIGENDIAN))
        return AVERROR_BUG;
    av_channel_layout_describe(&s->chlayout, buf, sizeof(buf));
    av_log(out->src, AV_LOG_VERBOSE, "sample_rate:%d chlayout:%s duration:%"PRId64"\n",
           s->sample_rate, buf, s->duration);
    return 0;
}
static int aeval_config_output(AVFilterLink *out)
{
    const EvalContext *s = out->src->priv;
    uint64_t status;
    return vive_expression_input((uintptr_t)out->src, s->same_chlayout, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

#include "expression_frame_io.h"
