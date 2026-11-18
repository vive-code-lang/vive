/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg adaptive affine projection, Copyright (c) 2023 Paul B Mahol. */
#include "aap.h"
#include "float_dsp_features.h"
#include "libavutil/intfloat.h"
#define FFV_FRAME_CONTEXT AudioAPContext
#define FFV_FRAME_FN(name) vap_##name
#define FFV_FRAME_ENTRY(name) vive_aap_##name
#include "paired_frame_adapter.h"

static AVFrame **aap_bank(AudioAPContext *s, uint64_t i)
{
    AVFrame **banks[] = { &s->offset, &s->delay, &s->coeffs, &s->tmp, &s->e, &s->p,
                          &s->x, &s->w, &s->dcoeffs, &s->tmpm, &s->itmpm, &s->row_order };
    return banks[i];
}

bool vap_shape(uint64_t handle, uint64_t kernel, uint64_t dot)
{
    AudioAPContext *s = ffv_pair_context(handle);
    s->kernel_size = kernel;
    s->dot_profile = dot;
    return true;
}

bool vap_ensure_bank(uint64_t handle, uint64_t index, uint64_t count, uint64_t *exists)
{
    AVFrame **frame = aap_bank(ffv_pair_context(handle), index);
    if (!*frame)
        *frame = ff_get_audio_buffer(ffv_pair_out(handle), count);
    *exists = *frame != NULL;
    return true;
}

bool vap_channels(uint64_t handle, uint64_t *count)
{
    *count = ffv_pair_out(handle)->ch_layout.nb_channels;
    return true;
}

bool vap_initialize_rows(uint64_t handle, uint64_t channel)
{
    AudioAPContext *s = ffv_pair_context(handle);
    return vive_aap_init_rows(s->row_order->extended_data[channel], s->projection * sizeof(uint32_t),
                              s->projection, HAVE_BIGENDIAN);
}

bool vap_release_bank(uint64_t handle, uint64_t index)
{
    av_frame_free(aap_bank(ffv_pair_context(handle), index));
    return true;
}

bool vap_channel(uint64_t handle, uint64_t ch)
{
    AudioAPContext *s = ffv_pair_context(handle);
    FFVivePairRun *run = ffv_pair_run(handle);
    const size_t width = av_get_bytes_per_sample(run->out->format);
    const size_t bytes = run->out->nb_samples * width;
    const size_t bank = s->kernel_size * width, vector = s->projection * width;
    const size_t matrix = s->projection * vector;
    return vive_aap_row(s->frame[0]->extended_data[ch], bytes, s->frame[1]->extended_data[ch], bytes,
                        run->out->extended_data[ch], bytes, s->delay->extended_data[ch], 2 * bank,
                        s->coeffs->extended_data[ch], 2 * bank, s->tmp->extended_data[ch], bank,
                        s->e->extended_data[ch], 2 * vector, s->p->extended_data[ch], (s->projection + 1) * sizeof(uint32_t),
                        s->x->extended_data[ch], 2 * (s->projection + s->order) * width,
                        s->w->extended_data[ch], vector, s->dcoeffs->extended_data[ch], bank,
                        s->tmpm->extended_data[ch], matrix, s->itmpm->extended_data[ch], matrix,
                        s->row_order->extended_data[ch], s->projection * sizeof(uint32_t),
                        s->offset->extended_data[ch], 3 * sizeof(uint32_t), s->order, s->projection,
                        av_float2int(s->mu), av_float2int(s->delta), s->output_mode, run->ctx->is_disabled,
                        s->dot_profile, width, HAVE_BIGENDIAN);
}

static int config_output(AVFilterLink *out)
{
    FFVivePairRun run = { .ctx = out->src };
    AudioAPContext *s = run.ctx->priv;
    uint64_t status;
    return vive_aap_config((uintptr_t)&run, s->order, s->projection, av_get_bytes_per_sample(out->format),
                           ff_vive_float_dsp_features(av_get_cpu_flags()), AVERROR(ENOMEM), AVERROR_BUG,
                           &status) ? (int)(int64_t)status : AVERROR_BUG;
}
