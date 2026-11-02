/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ASETNSAMPLES_BODY
#define VIVE_ASETNSAMPLES_BODY <vive_asetnsamples.h>
#endif
#include VIVE_ASETNSAMPLES_BODY

bool ff_vive_asn_options(uint64_t job, uint64_t *n, uint64_t *pad, uint64_t *disabled)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)job;
    ASNSContext *s = ctx->priv;
    *n = s->nb_out_samples;
    *pad = s->pad;
    *disabled = ctx->is_disabled;
    return true;
}

bool ff_vive_asn_sample_count(uint64_t address, uint64_t *count)
{
    *count = ((AVFrame *)(uintptr_t)address)->nb_samples;
    return true;
}

bool ff_vive_asn_copy_props(uint64_t output, uint64_t input, uint64_t *code)
{
    int ret = av_frame_copy_props((AVFrame *)(uintptr_t)output, (AVFrame *)(uintptr_t)input);
    if (ret < 0) {
        *code = (int64_t)ret;
        return false;
    }
    return true;
}

bool ff_vive_asn_copy_samples(uint64_t output, uint64_t input, uint64_t count)
{
    AVFrame *src = (AVFrame *)(uintptr_t)input, *dst = (AVFrame *)(uintptr_t)output;
    av_samples_copy(dst->extended_data, src->extended_data, 0, 0, (int)count, src->ch_layout.nb_channels, src->format);
    return true;
}

bool ff_vive_asn_silence(uint64_t output, uint64_t input, uint64_t from, uint64_t count)
{
    AVFrame *src = (AVFrame *)(uintptr_t)input, *dst = (AVFrame *)(uintptr_t)output;
    av_samples_set_silence(dst->extended_data, (int)from, (int)count, src->ch_layout.nb_channels, src->format);
    return true;
}

bool ff_vive_asn_queued_samples(uint64_t input, uint64_t *count)
{
    *count = ff_inlink_queued_samples((AVFilterLink *)(uintptr_t)input);
    return true;
}

bool ff_vive_asn_ready(uint64_t job)
{
    ff_filter_set_ready((AVFilterContext *)(uintptr_t)job, 100);
    return true;
}
