/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_quant_state.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include <limits.h>

typedef struct FFViveAacQuantization {
    AACEncContext *encoder;
    const float *input, *scaled;
    int size, scale_idx, cb;
    float lambda, limit;
} FFViveAacQuantization;

/* The checked entry view reads RD and the cache key. FFmpeg's quantizer
 * writes bits and energy through its original, typed output parameters. */
_Static_assert(offsetof(AACQuantizeBandCostCacheEntry, rd) == 0 &&
               offsetof(AACQuantizeBandCostCacheEntry, cb) == 12 &&
               offsetof(AACQuantizeBandCostCacheEntry, rtz) == 13 &&
               offsetof(AACQuantizeBandCostCacheEntry, generation) == 14,
               "AAC quantization cache entry layout");

static inline float quantize_band_cost_cached(AACEncContext *s, int w, int g, const float *in,
        const float *scaled, int size, int scale_idx, int cb, float lambda, float uplim,
        int *bits, float *energy, int rtz)
{
    AACQuantizeBandCostCacheEntry *entry;
    FFViveAacQuantization request = { s, in, scaled, size, scale_idx, cb, lambda, uplim };
    uint64_t cost;
    av_assert1(scale_idx >= 0 && scale_idx < 256);
    entry = &s->quantize_band_cost_cache[scale_idx][w * 16 + g];
    av_assert0(vive_aacq_cache_cost((uintptr_t)&request, (uint8_t *)entry, sizeof(*entry),
                                   s->quantize_band_cost_cache_generation, cb, rtz,
                                   CHAR_MIN < 0, HAVE_BIGENDIAN, &cost));
    if (bits)
        *bits = entry->bits;
    if (energy)
        *energy = entry->energy;
    return av_int2float(cost);
}
