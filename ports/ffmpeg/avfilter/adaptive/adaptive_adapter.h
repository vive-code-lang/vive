/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg normalized adaptive filters, Copyright (c) 2019 Paul B Mahol. */
#include "adaptive.h"
#include "adaptive_precision.h"
#include "libavutil/intfloat.h"

#define FFV_FRAME_CONTEXT AudioNLMSContext
#define FFV_FRAME_FN(name) vad_##name
#define FFV_FRAME_ENTRY(name) vive_adaptive_##name
#include "paired_frame_adapter.h"

bool vad_channel(uint64_t h, uint64_t channel)
{
    AudioNLMSContext *s = ffv_pair_context(h);
    AVFrame *out = ffv_pair_run(h)->out;
    unsigned width = av_get_bytes_per_sample(out->format);
    size_t bytes = (size_t)out->nb_samples * width;
    size_t bank = (size_t)s->kernel_size * width;
    int offset;
    uint64_t next;
    memcpy(&offset, s->offset->extended_data[channel], sizeof(offset));
    if (!vive_adaptive_row(s->frame[0]->extended_data[channel], bytes, s->frame[1]->extended_data[channel], bytes,
                           out->extended_data[channel], bytes, s->delay->extended_data[channel], 2 * bank,
                           s->coeffs->extended_data[channel], 2 * bank, s->tmp->extended_data[channel], bank,
                           s->order, offset, av_float2int(s->mu), av_float2int(s->eps), av_float2int(s->leakage),
                           s->output_mode, s->anlmf, ffv_pair_run(h)->ctx->is_disabled, width, HAVE_BIGENDIAN,
                           s->dot_profile, s->mul_profile, s->mac_profile, &next))
        return false;
    offset = (int)next;
    memcpy(s->offset->extended_data[channel], &offset, sizeof(offset));
    return true;
}

bool vad_allocate_dsp(uint64_t h)
{
    AudioNLMSContext *s = ffv_pair_context(h);
    s->fdsp = avpriv_float_dsp_alloc(0);
    return s->fdsp != NULL;
}

bool vad_release_dsp(uint64_t h)
{
    av_freep(&ffv_pair_context(h)->fdsp);
    return true;
}

bool vad_set_kernel(uint64_t h, uint64_t kernel)
{
    ffv_pair_context(h)->kernel_size = kernel;
    return true;
}

static AVFrame **vad_buffer(AudioNLMSContext *s, uint64_t bank)
{
    AVFrame **slots[] = {&s->offset, &s->delay, &s->coeffs, &s->tmp};
    return slots[bank];
}

bool vad_ensure_buffer(uint64_t h, uint64_t bank, uint64_t samples, uint64_t *ok)
{
    AVFrame **slot = vad_buffer(ffv_pair_context(h), bank);
    if (!*slot)
        *slot = ff_get_audio_buffer(ffv_pair_out(h), samples);
    *ok = *slot != NULL;
    return true;
}

bool vad_configure_math(uint64_t h)
{
    AudioNLMSContext *s = ffv_pair_context(h);
    return adaptive_dsp_profile(s->fdsp, av_get_bytes_per_sample(ffv_pair_out(h)->format),
                                &s->dot_profile, &s->mul_profile, &s->mac_profile);
}

bool vad_release_buffer(uint64_t h, uint64_t bank)
{
    av_frame_free(vad_buffer(ffv_pair_context(h), bank));
    return true;
}

static int config_output(AVFilterLink *out)
{
    FFVivePairRun run = { .ctx = out->src };
    AudioNLMSContext *s = run.ctx->priv;
    uint64_t code;
    s->anlmf = !strcmp(run.ctx->filter->name, "anlmf");
    return vive_adaptive_config((uintptr_t)&run, s->order, AVERROR(ENOMEM), &code)
        ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold int init(AVFilterContext *ctx)
{
    FFVivePairRun run = { .ctx = ctx };
    uint64_t code;
    return vive_adaptive_init((uintptr_t)&run, AVERROR(ENOMEM), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
