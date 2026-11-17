/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "plugin_host_adapter.h"
VIVE_PLUGIN_FORMAT_HOST(ladspa)

bool vlad_alloc_handles(uint64_t h, uint64_t count)
{
    LADSPAContext *s = lp_state(h);
    s->nb_handles = 0;
    s->handles = av_calloc(count, sizeof(*s->handles));
    return s->handles != NULL;
}
bool vlad_instantiate(uint64_t h, uint64_t i, uint64_t rate)
{
    LADSPAContext *s = lp_state(h);
    s->handles[i] = s->desc->instantiate(s->desc, rate);
    if (!s->handles[i]) return false;
    s->nb_handles = i + 1; /* cleanup owns only constructed instances */
    return true;
}
bool vlad_control(uint64_t h, uint64_t i, uint64_t output, uint64_t port)
{
    LADSPAContext *s = lp_state(h);
    const unsigned long *map = output ? s->ocmap : s->icmap;
    LADSPA_Data *values = output ? s->octlv : s->ictlv;
    s->desc->connect_port(s->handles[i], map[port], &values[port]);
    return true;
}
bool vlad_start(uint64_t h, uint64_t i)
{
    LADSPAContext *s = lp_state(h);
    if (s->desc->activate) s->desc->activate(s->handles[i]);
    return true;
}
bool vlad_log_handles(uint64_t h, uint64_t count) { av_log(lp_ctx(h), AV_LOG_DEBUG, "handles: %d\n", (int)count); return true; }
bool vlad_log_instantiate(uint64_t h) { av_log(lp_ctx(h), AV_LOG_ERROR, "Could not instantiate plugin.\n"); return true; }
bool vlad_copy_format(uint64_t h)
{
    AVFilterContext *ctx = lp_ctx(h);
    ctx->outputs[0]->format = ctx->inputs[0]->format;
    ctx->outputs[0]->sample_rate = ctx->inputs[0]->sample_rate;
    return true;
}
bool vlad_copy_layout(uint64_t h, uint64_t *status)
{
    AVFilterContext *ctx = lp_ctx(h);
    *status = av_channel_layout_copy(&ctx->outputs[0]->ch_layout, &ctx->inputs[0]->ch_layout);
    return true;
}
bool vlad_output_clock(uint64_t h, uint64_t rate)
{
    AVFilterLink *out = lp_ctx(h)->outputs[0];
    out->sample_rate = rate; out->time_base = (AVRational){1, (int)rate};
    return true;
}

static int config_input(AVFilterLink *link)
{
    AVFilterContext *ctx = link->dst;
    const LADSPAContext *s = ctx->priv;
    uint64_t status;
    return vive_ladspa_connect((uintptr_t)ctx, s->nb_inputs, s->nb_outputs, s->nb_inputcontrols,
                               s->nb_outputcontrols, link->ch_layout.nb_channels, link->sample_rate,
                               AVERROR(ENOMEM), AVERROR_EXTERNAL, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int config_output(AVFilterLink *link)
{
    AVFilterContext *ctx = link->src;
    const LADSPAContext *s = ctx->priv;
    uint64_t status;
    return vive_ladspa_config_output((uintptr_t)ctx, ctx->nb_inputs, s->nb_inputs, s->nb_outputs,
                                     s->nb_inputcontrols, s->nb_outputcontrols, link->ch_layout.nb_channels,
                                     s->sample_rate, AVERROR(ENOMEM), AVERROR_EXTERNAL, &status)
            ? (int)(int64_t)status : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const LADSPAContext *s = ctx->priv;
    VivePluginFormats formats = { .ctx = ctx, .in = in, .out = out, .rate = s->sample_rate };
    uint64_t status;
    return vive_ladspa_plugin_formats((uintptr_t)&formats, s->nb_inputs, s->nb_outputs, 1, &status)
            ? (int)(int64_t)status : AVERROR_BUG;
}
