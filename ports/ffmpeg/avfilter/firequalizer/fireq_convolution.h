/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_CONVOLUTION_H
#define VIVE_FIREQ_CONVOLUTION_H
#include "fireq_convolution_api.h"

enum FireqConvolutionMode { FIREQ_LINEAR, FIREQ_MINIMUM, FIREQ_STEREO };

bool vfeq_convolution_tx(uint8_t *time, size_t time_bytes, uint8_t *frequency, size_t frequency_bytes,
                         uint64_t host, uint64_t mode, uint64_t inverse)
{
    FIREqualizerContext *s = (FIREqualizerContext *)(uintptr_t)host;
    if (mode == FIREQ_STEREO)
        s->fft_fn(s->fft_ctx, inverse ? time : frequency, inverse ? frequency : time,
                  sizeof(AVComplexFloat));
    else if (inverse)
        s->irdft_fn(s->irdft, time, frequency, sizeof(AVComplexFloat));
    else
        s->rdft_fn(s->rdft, frequency, time, sizeof(float));
    return true;
}

static bool fireq_convolution(FIREqualizerContext *s, const float *kernel, void *history,
                              OverlapIndex *idx, float *left, float *right, int count,
                              enum FireqConvolutionMode mode)
{
    const size_t lanes = mode == FIREQ_STEREO ? 2 : 1;
    const size_t samples = (size_t)count * sizeof(float);
    const size_t length = s->rdft_len;
    uint64_t bank, overlap;
    if (!vive_fireq_convolute((uintptr_t)s, (const uint8_t *)kernel, 2 * length * sizeof(float),
                              history, 2 * length * lanes * sizeof(float),
                              (uint8_t *)s->tx_buf, 2 * (length + 2) * sizeof(float),
                              (uint8_t *)left, samples, (uint8_t *)right, right ? samples : 0,
                              mode, length, s->fir_len, s->nsamples_max,
                              idx->buf_idx, idx->overlap_idx, HAVE_BIGENDIAN, &bank, &overlap))
        return false;
    idx->buf_idx = bank;
    idx->overlap_idx = overlap;
    return true;
}

#endif
