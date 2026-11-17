/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "biquads_adapter.h"
#include "config_adapter.h"

typedef struct ThreadData {
    AVFrame *in, *out;
    int eof;
    atomic_bool refused;
} ThreadData;

typedef struct BiquadChannelJob {
    AVFilterContext *ctx;
    ThreadData *td;
    int ch;
} BiquadChannelJob;

static int filter_channel(AVFilterContext *ctx, void *arg, int jobnr, int nb_jobs)
{
    AVFilterLink *in = ctx->inputs[0];
    BiquadsContext *s = ctx->priv;
    ThreadData *td = arg;
    int start = td->in->ch_layout.nb_channels * jobnr / nb_jobs;
    int end = td->in->ch_layout.nb_channels * (jobnr + 1) / nb_jobs;
    for (int ch = start; ch < end; ++ch) {
        enum AVChannel id = av_channel_layout_channel_from_index(&in->ch_layout, ch);
        bool selected = av_channel_layout_index_from_channel(&s->ch_layout, id) >= 0;
        BiquadChannelJob job = { ctx, td, ch };
        if (!vive_biquad_channel((uintptr_t)&job, selected, td->in == td->out, s->block_samples,
                                 td->eof, td->in->nb_samples, s->nb_samples)) {
            atomic_store_explicit(&td->refused, true, memory_order_relaxed);
            return AVERROR_BUG;
        }
    }
    return 0;
}

#include "biquads_frame_io.h"

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in,
                         AVFilterFormatsConfig **out)
{
    BiquadsContext *s = ctx->priv;
    uint64_t why;
    return vive_biquad_formats((uintptr_t)ctx, (uintptr_t)in, (uintptr_t)out, s->precision, &why)
         ? -(int64_t)why : AVERROR_BUG;
}

static int config_output(AVFilterLink *out)
{
    return config_filter(out, 1);
}

static int activate(AVFilterContext *ctx)
{
    BiquadsContext *s = ctx->priv;
    uint64_t why;
    return vive_biquad_activate((uintptr_t)ctx->inputs[0], s->block_samples,
                                -(int64_t)FFERROR_NOT_READY, &why)
         ? -(int64_t)why : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    uint64_t why;
    return vive_biquad_command((uintptr_t)ctx, (uintptr_t)cmd, (uintptr_t)args, (uintptr_t)res,
                               res_len, flags, &why) ? -(int64_t)why : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    vive_biquad_uninit((uintptr_t)ctx);
}
