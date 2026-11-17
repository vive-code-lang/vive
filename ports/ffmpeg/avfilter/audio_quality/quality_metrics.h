/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AUDIO_QUALITY_METRICS_H
#define VIVE_FFMPEG_AUDIO_QUALITY_METRICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static inline double vqa_real(uint64_t bits)
{
    double x;
    memcpy(&x, &bits, sizeof(x));
    return x;
}

static inline bool vqa_bits(double x, uint64_t *bits)
{
    memcpy(bits, &x, sizeof(x));
    return true;
}

static inline bool vqa_log(uint64_t x, uint64_t *bits) { return vqa_bits(log(vqa_real(x)), bits); }
static inline bool vqa_log10(uint64_t x, uint64_t *bits) { return vqa_bits(log10(vqa_real(x)), bits); }
static inline bool vqa_max_zero(uint64_t x, uint64_t *bits) { return vqa_bits(fmax(0., vqa_real(x)), bits); }

bool vive_quality_accumulate(const uint8_t *input, size_t input_bytes, const uint8_t *reference,
                             size_t reference_bytes, uint8_t *stats, size_t stats_bytes,
                             uint64_t width, uint64_t mode, uint64_t big);
bool vive_quality_metric(const uint8_t *stats, size_t stats_bytes, uint64_t mode, uint64_t maximum,
                         uint64_t samples, uint64_t big, uint64_t *result);
#endif
