/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "decorrelate.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vdc_ctx(uint64_t ctx) { return (AVFilterContext *)(uintptr_t)ctx; }
static ADecorrelateContext *vdc_state(uint64_t ctx) { return vdc_ctx(ctx)->priv; }
static AVFrame *vdc_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vdc_random_seed(uint64_t ctx, uint64_t *seed)
{
    *seed = vdc_state(ctx)->seed = av_get_random_seed();
    return true;
}

bool vdc_allocate_table(uint64_t ctx, uint64_t channels)
{
    ADecorrelateContext *s = vdc_state(ctx);
    s->nb_channels = channels;
    s->ap = av_calloc(channels, sizeof(*s->ap));
    return s->ap != NULL;
}

bool vdc_allocate_stage(uint64_t ctx, uint64_t channel, uint64_t stage, uint64_t length,
                        uint64_t b0, uint64_t b1, uint64_t a1)
{
    APContext *ap = &vdc_state(ctx)->ap[channel][stage];
    ap->len = length;
    ap->mx = av_calloc(length, sizeof(*ap->mx));
    ap->my = av_calloc(length, sizeof(*ap->my));
    ap->b0 = av_int2double(b0);
    ap->b1 = av_int2double(b1);
    ap->a0 = 1.;
    ap->a1 = av_int2double(a1);
    return ap->mx && ap->my;
}

bool vdc_release_stage(uint64_t ctx, uint64_t channel, uint64_t stage)
{
    APContext *ap = &vdc_state(ctx)->ap[channel][stage];
    av_freep(&ap->mx);
    av_freep(&ap->my);
    return true;
}

bool vdc_release_table(uint64_t ctx)
{
    av_freep(&vdc_state(ctx)->ap);
    return true;
}

static int config_input(AVFilterLink *link)
{
    ADecorrelateContext *s = link->dst->priv;
    uint8_t workspace[88], digest[16];
    uint64_t status;
    if (!vive_decorrelate_config((uint8_t *)&s->c, sizeof(s->c), workspace, sizeof(workspace), digest,
                                 sizeof(digest), (uintptr_t)link->dst, s->seed, link->ch_layout.nb_channels,
                                 s->stages, link->sample_rate, HAVE_BIGENDIAN, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

typedef struct VDCPlanes {
    AVFrame *in, *out;
} VDCPlanes;

bool vdc_run_stage(uint64_t ctx, uint64_t work, uint64_t channel, uint64_t stage)
{
    VDCPlanes *job = (VDCPlanes *)(uintptr_t)work;
    APContext *ap = &vdc_state(ctx)->ap[channel][stage];
    const uint8_t *src = stage == 0 && job->in != job->out ? job->in->extended_data[channel] : NULL;
    size_t bytes = (size_t)job->out->nb_samples * sizeof(double), ring = (size_t)ap->len * sizeof(double);
    uint64_t next;
    if (!vive_decorrelate_stage(src, src ? bytes : 0, job->out->extended_data[channel], bytes,
                                (uint8_t *)ap->mx, ring, (uint8_t *)ap->my, ring, ap->p, av_double2int(ap->b0),
                                av_double2int(ap->b1), av_double2int(ap->a0), av_double2int(ap->a1),
                                HAVE_BIGENDIAN, &next))
        return false;
    ap->p = next;
    return true;
}

static int vdc_slice(AVFilterContext *ctx, void *job, int slice, int count)
{
    ADecorrelateContext *s = ctx->priv;
    return vive_decorrelate_slice((uintptr_t)ctx, (uintptr_t)job, s->nb_channels, s->stages, slice, count)
           ? 0 : AVERROR_BUG;
}

bool vdc_execute(uint64_t ctx, uint64_t input, uint64_t output, uint64_t jobs)
{
    VDCPlanes planes = { vdc_frame(input), vdc_frame(output) };
    return ff_filter_execute(vdc_ctx(ctx), vdc_slice, &planes, NULL, jobs) >= 0;
}

bool vdc_new_frame(uint64_t ctx, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vdc_frame(input);
    AVFrame *out = ff_get_audio_buffer(vdc_ctx(ctx)->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vdc_free_frame(uint64_t raw)
{
    AVFrame *frame = vdc_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vdc_send_frame(uint64_t ctx, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vdc_ctx(ctx)->outputs[0], vdc_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    AVFilterContext *ctx = inlink->dst;
    uint64_t status;
    if (!vive_decorrelate_frame((uintptr_t)ctx, (uintptr_t)in, av_frame_is_writable(in),
                                inlink->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx),
                                AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    ADecorrelateContext *s = ctx->priv;
    vive_decorrelate_uninit((uintptr_t)ctx, s->nb_channels, s->stages, s->ap != NULL);
}
