/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg FIREqualizer, Copyright (c) 2016 Muhammad Faiz. */
#ifndef VIVE_FIREQ_SETUP_H
#define VIVE_FIREQ_SETUP_H
#include "fireq_setup_api.h"
#include "libavutil/intfloat.h"

static AVFilterContext *fqu_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static FIREqualizerContext *fqu_state(uint64_t h) { return fqu_ctx(h)->priv; }

#define FIREQ_TX(slot, fn) \
bool vfireq_open_##slot(uint64_t h, uint64_t n, uint64_t inverse, uint64_t complex_fft, \
                        uint64_t factor, uint64_t *status) \
{ \
    FIREqualizerContext *s = fqu_state(h); \
    float scale = av_int2float((uint32_t)factor); \
    *status = av_tx_init(&s->slot, &s->fn, complex_fft ? AV_TX_FLOAT_FFT : AV_TX_FLOAT_RDFT, \
                         inverse, n, &scale, 0); \
    return true; \
} \
bool vfireq_close_##slot(uint64_t h) { av_tx_uninit(&fqu_state(h)->slot); return true; }
FIREQ_TX(rdft, rdft_fn)
FIREQ_TX(irdft, irdft_fn)
FIREQ_TX(fft_ctx, fft_fn)
FIREQ_TX(cepstrum_rdft, cepstrum_rdft_fn)
FIREQ_TX(cepstrum_irdft, cepstrum_irdft_fn)
FIREQ_TX(analysis_irdft, analysis_irdft_fn)
FIREQ_TX(analysis_rdft, analysis_rdft_fn)
#undef FIREQ_TX

#define FIREQ_BUFFER(slot, allocate) \
bool vfireq_alloc_##slot(uint64_t h, uint64_t n) \
{ \
    FIREqualizerContext *s = fqu_state(h); \
    s->slot = allocate(n, sizeof(*s->slot)); \
    return s->slot != NULL; \
} \
bool vfireq_free_##slot(uint64_t h) { av_freep(&fqu_state(h)->slot); return true; }
FIREQ_BUFFER(analysis_buf, av_malloc_array)
FIREQ_BUFFER(analysis_tbuf, av_malloc_array)
FIREQ_BUFFER(dump_buf, av_malloc_array)
FIREQ_BUFFER(kernel_tmp_buf, av_malloc_array)
FIREQ_BUFFER(kernel_tmp_tbuf, av_malloc_array)
FIREQ_BUFFER(kernel_buf, av_malloc_array)
FIREQ_BUFFER(tx_buf, av_malloc_array)
FIREQ_BUFFER(cepstrum_buf, av_malloc_array)
FIREQ_BUFFER(cepstrum_tbuf, av_malloc_array)
FIREQ_BUFFER(conv_buf, av_calloc)
FIREQ_BUFFER(conv_idx, av_calloc)
#undef FIREQ_BUFFER

bool vfireq_free_commands(uint64_t h)
{
    FIREqualizerContext *s = fqu_state(h);
    av_freep(&s->gain_cmd);
    av_freep(&s->gain_entry_cmd);
    return true;
}
bool vfireq_bad_geometry(uint64_t h, uint64_t accuracy)
{
    if (accuracy)
        av_log(fqu_ctx(h), AV_LOG_ERROR, "too small accuracy, please increase it.\n");
    else
        av_log(fqu_ctx(h), AV_LOG_ERROR, "too large delay, please decrease it.\n");
    return true;
}
bool vfireq_shape(uint64_t h, uint64_t fir, uint64_t fft, uint64_t analysis,
                  uint64_t cepstrum, uint64_t block, uint64_t tail)
{
    AVFilterContext *ctx = fqu_ctx(h);
    FIREqualizerContext *s = ctx->priv;
    const AVFilterLink *in = ctx->inputs[0];
    s->fir_len = fir; s->rdft_len = fft; s->analysis_rdft_len = analysis;
    s->cepstrum_len = cepstrum; s->nsamples_max = block; s->remaining = tail;
    s->next_pts = 0; s->frame_nsamples_max = 0;
    av_log(ctx, AV_LOG_DEBUG, "sample_rate = %d, channels = %d, analysis_rdft_len = %d, rdft_len = %d, fir_len = %d, nsamples_max = %d.\n",
           in->sample_rate, in->ch_layout.nb_channels, s->analysis_rdft_len, s->rdft_len, s->fir_len, s->nsamples_max);
    return true;
}
bool vfireq_fixed(uint64_t h, uint64_t block)
{
    FilterLink *link = ff_filter_link(fqu_ctx(h)->inputs[0]);
    link->min_samples = link->max_samples = block;
    return true;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    const FIREqualizerContext *s = ctx->priv;
    uint64_t status;
    return vive_fireq_config((uintptr_t)ctx, in->sample_rate, in->ch_layout.nb_channels,
                             av_double2int(s->delay), av_double2int(s->accuracy), s->fft2, s->multi,
                             s->min_phase, s->dumpfile != NULL, s->fixed, AVERROR(EINVAL), AVERROR(ENOMEM),
                             &status) ? (int)status : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { av_assert0(vive_fireq_close((uintptr_t)ctx)); }
#endif
