/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg recursive least-squares filter, Copyright (c) 2023 Paul B Mahol. */
#include "rls.h"
#include "float_dsp_features.h"
#include "libavutil/intfloat.h"
#define FFV_FRAME_CONTEXT AudioRLSContext
#define FFV_FRAME_FN(name) vrl_##name
#define FFV_FRAME_ENTRY(name) vive_arls_##name
#include "paired_frame_adapter.h"

bool vrl_set_shape(uint64_t handle, uint64_t kernel, uint64_t profile)
{
    AudioRLSContext *s = ffv_pair_context(handle);
    s->kernel_size = kernel;
    s->dot_profile = profile;
    return true;
}

static AVFrame **rls_bank(AudioRLSContext *s, uint64_t bank)
{
    AVFrame **banks[] = { &s->offset, &s->delay, &s->coeffs, &s->gains,
                          &s->p, &s->dp, &s->u, &s->tmp };
    return banks[bank];
}

bool vrl_ensure_bank(uint64_t handle, uint64_t bank, uint64_t samples, uint64_t *exists)
{
    AVFrame **frame = rls_bank(ffv_pair_context(handle), bank);
    if (!*frame)
        *frame = ff_get_audio_buffer(ffv_pair_out(handle), samples);
    *exists = *frame != NULL;
    return true;
}

bool vrl_plane_count(uint64_t handle, uint64_t *count)
{
    *count = ffv_pair_out(handle)->ch_layout.nb_channels;
    return true;
}

bool vrl_initialize_plane(uint64_t handle, uint64_t ch, uint64_t initial)
{
    AudioRLSContext *s = ffv_pair_context(handle);
    unsigned width = av_get_bytes_per_sample(ffv_pair_out(handle)->format);
    size_t bytes = (size_t)s->kernel_size * s->kernel_size * width;
    int offset = initial;
    memcpy(s->offset->extended_data[ch], &offset, sizeof(offset));
    return vive_arls_diagonal(s->p->extended_data[ch], bytes, s->kernel_size,
                              av_float2int(s->delta), width, HAVE_BIGENDIAN);
}

bool vrl_release_bank(uint64_t handle, uint64_t bank)
{
    av_frame_free(rls_bank(ffv_pair_context(handle), bank));
    return true;
}

bool vrl_channel(uint64_t handle, uint64_t ch)
{
    AudioRLSContext *s = ffv_pair_context(handle);
    FFVivePairRun *run = ffv_pair_run(handle);
    unsigned width = av_get_bytes_per_sample(run->out->format);
    size_t bytes = (size_t)run->out->nb_samples * width;
    size_t bank = (size_t)s->kernel_size * width;
    size_t matrix = bank * s->kernel_size;
    int offset;
    uint64_t next;
    memcpy(&offset, s->offset->extended_data[ch], sizeof(offset));
    if (!vive_arls_row(s->frame[0]->extended_data[ch], bytes, s->frame[1]->extended_data[ch], bytes,
                       run->out->extended_data[ch], bytes, s->delay->extended_data[ch], 2 * bank,
                       s->coeffs->extended_data[ch], 2 * bank, s->gains->extended_data[ch], bank,
                       s->u->extended_data[ch], bank, s->tmp->extended_data[ch], bank,
                       s->p->extended_data[ch], matrix, s->dp->extended_data[ch], matrix,
                       s->order, offset, av_float2int(s->lambda), s->output_mode, run->ctx->is_disabled,
                       width, HAVE_BIGENDIAN, s->dot_profile, &next))
        return false;
    offset = next;
    memcpy(s->offset->extended_data[ch], &offset, sizeof(offset));
    return true;
}

static int config_output(AVFilterLink *out)
{
    FFVivePairRun run = { .ctx = out->src };
    AudioRLSContext *s = run.ctx->priv;
    uint64_t status;
    return vive_arls_config((uintptr_t)&run, s->order, av_get_bytes_per_sample(out->format),
                            ff_vive_float_dsp_features(av_get_cpu_flags()), AVERROR(ENOMEM), AVERROR_BUG,
                            &status) ? (int)(int64_t)status : AVERROR_BUG;
}
