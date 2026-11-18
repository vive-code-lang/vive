/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "stereo_effects_adapter.h"
#include "stereotools.h"

static int config_input(AVFilterLink *link)
{
    StereoToolsContext *s = link->dst->priv;
    uint64_t length;
    const double opts[] = {
        s->level_in, s->level_out, s->slev, s->mlev, s->base, s->sbal,
        s->mpan, s->balance_in, s->balance_out, s->phase, s->sc_level, s->delay,
    };
    if (!vive_stereotools_ring(link->sample_rate, &length))
        return AVERROR_BUG;
    s->length = length;
    if (!s->buffer)
        s->buffer = av_calloc(s->length, sizeof(*s->buffer));
    if (!s->buffer)
        return AVERROR(ENOMEM);
    return vive_stereotools_plan((const uint8_t *)opts, sizeof(opts),
                                 (uint8_t *)s->plan, sizeof(s->plan), link->sample_rate,
                                 s->bmode_in, s->bmode_out, HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}

static bool tools_plane(AVFilterContext *ctx, StereoPlane plane)
{
    StereoToolsContext *s = ctx->priv;
    unsigned flags = s->softclip | (s->mute_l << 1) | (s->mute_r << 2) |
                     (s->phase_l << 3) | (s->phase_r << 4);
    uint64_t next;
    if (!vive_stereotools_process(plane.src, plane.src_size, (const uint8_t *)s->plan, sizeof(s->plan),
                                  plane.dst, plane.size, (uint8_t *)s->buffer, s->length * sizeof(double),
                                  s->pos, s->mode, flags, ctx->is_disabled, HAVE_BIGENDIAN, &next))
        return false;
    s->pos = next;
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    return ff_vive_stereo_frame(link, in, tools_plane);
}

typedef struct StereoCommand {
    AVFilterContext *ctx;
    const char *cmd, *args;
    char *result;
    int len, flags;
} StereoCommand;

bool ff_vst_option(uint64_t raw, uint64_t *status)
{
    StereoCommand *c = (StereoCommand *)(uintptr_t)raw;
    *status = ff_filter_process_command(c->ctx, c->cmd, c->args, c->result, c->len, c->flags);
    return true;
}

bool ff_vst_configure(uint64_t raw, uint64_t *status)
{
    StereoCommand *c = (StereoCommand *)(uintptr_t)raw;
    *status = config_input(c->ctx->inputs[0]);
    return true;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *result, int len, int flags)
{
    StereoCommand command = {ctx, cmd, args, result, len, flags};
    uint64_t status;
    if (!vive_stereotools_command((uintptr_t)&command, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
