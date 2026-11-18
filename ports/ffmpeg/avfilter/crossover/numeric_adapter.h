/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "crossover.h"
#include "libavutil/intfloat.h"

typedef struct {
    AVFrame *input;
    AVFrame **outputs;
    const uint8_t *coeff;
    uint8_t *history;
    size_t stride;
    AVFloatDSPContext *dsp;
} VCrossAudio;

static const uint8_t *ff_vive_crossover_source(const VCrossAudio *job, uint64_t band, uint64_t channel)
{
    return (band == UINT64_MAX ? job->input : job->outputs[band])->extended_data[channel];
}

bool ff_vive_crossover_gain_plane(uint64_t raw, uint64_t channel, uint64_t source, uint64_t target,
                    uint64_t gain, uint64_t negate)
{
    VCrossAudio *job = (VCrossAudio *)(uintptr_t)raw;
    size_t width = av_get_bytes_per_sample(job->input->format);
    int n = FFALIGN(job->input->nb_samples, width);
    const uint8_t *src = ff_vive_crossover_source(job, source, channel);
    uint8_t *dst = job->outputs[target]->extended_data[channel];
    uint64_t bits;
    if (!vive_cx_gain(gain, negate, width, &bits))
        return false;
    if (width == sizeof(float))
        job->dsp->vector_fmul_scalar((float *)dst, (const float *)src, av_int2float(bits), n);
    else
        job->dsp->vector_dmul_scalar((double *)dst, (const double *)src, av_int2double(bits), n);
    return true;
}

bool ff_vive_crossover_filter_plane(uint64_t raw, uint64_t channel, uint64_t source, uint64_t target,
                      uint64_t bank, uint64_t pair, uint64_t stages)
{
    VCrossAudio *job = (VCrossAudio *)(uintptr_t)raw;
    size_t width = av_get_bytes_per_sample(job->input->format);
    size_t bytes = job->input->nb_samples * width;
    const uint8_t *src = ff_vive_crossover_source(job, source, channel);
    uint8_t *dst = job->outputs[target]->extended_data[channel];
    uint8_t *state = job->history + channel * job->stride + pair * 2 * width;
    return vive_cx_cascade(src == dst ? NULL : src, src == dst ? 0 : bytes, dst, bytes,
                           job->coeff + bank * 64, stages * 64, state, stages * 2 * width,
                           stages, width, HAVE_BIGENDIAN);
}
