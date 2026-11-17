/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "frame_permissions.h"

static AVFilterLink *vpr_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vpr_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vpr_entropy(uint64_t *seed)
{
    *seed = av_get_random_seed();
    return true;
}

bool vpr_seed(uint64_t raw, uint64_t seed)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)raw;
    PermsContext *s = ctx->priv;
    s->random_seed = seed;
    av_log(ctx, AV_LOG_INFO, "random seed: 0x%08"PRIx32"\n", (uint32_t)seed);
    return true;
}

bool vpr_trace(uint64_t link, uint64_t from, uint64_t to)
{
    static const char *const modes[] = { "RO", "RW" };
    av_log(vpr_link(link)->dst, AV_LOG_VERBOSE, "%s -> %s%s\n", modes[from], modes[to],
           from == to ? " (no-op)" : "");
    return true;
}

bool vpr_clone(uint64_t input, uint64_t *out)
{
    AVFrame *clone = av_frame_clone(vpr_frame(input));
    if (!clone)
        return false;
    *out = (uintptr_t)clone;
    return true;
}

bool vpr_writable(uint64_t link, uint64_t input, uint64_t *out, uint64_t *why)
{
    AVFrame *frame = vpr_frame(input);
    int status = ff_inlink_make_frame_writable(vpr_link(link), &frame);
    if (status < 0) {
        *why = status;
        return false;
    }
    *out = (uintptr_t)frame;
    return true;
}

bool vpr_free(uint64_t raw)
{
    AVFrame *frame = vpr_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vpr_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vpr_link(link)->dst->outputs[0], vpr_frame(raw));
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    PermsContext *s = ctx->priv;
    uint8_t workspace[64];
    return vive_permissions_init(s->rng, sizeof(s->rng), workspace, sizeof(workspace),
                                 (uintptr_t)ctx, s->random_seed)
         ? 0 : AVERROR_BUG;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *frame)
{
    PermsContext *s = inlink->dst->priv;
    uint64_t status;
    return vive_permissions_frame(s->rng, sizeof(s->rng), (uintptr_t)inlink, (uintptr_t)frame,
                                   s->mode, av_frame_is_writable(frame), AVERROR(ENOMEM), &status)
         ? (int)(int64_t)status : AVERROR_BUG;
}
