/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/aacenc_quantization.h"

bool ff_vive_aacq_evaluate(uint64_t handle, uint8_t *slot, size_t size, uint64_t *rd)
{
    const FFViveAacQuantization *q = (const FFViveAacQuantization *)(uintptr_t)handle;
    AACQuantizeBandCostCacheEntry *entry = (AACQuantizeBandCostCacheEntry *)slot;
    float cost = quantize_band_cost(q->encoder, q->input, q->scaled, q->size, q->scale_idx, q->cb,
                                    q->lambda, q->limit, &entry->bits, &entry->energy);
    *rd = av_float2int(cost);
    return true;
}

static void ff_vive_aacq_cache_reset(AACEncContext *s)
{
    uint64_t next;
    av_assert0(vive_aacq_cache_reset((uint8_t *)s->quantize_band_cost_cache, sizeof(s->quantize_band_cost_cache),
                                    s->quantize_band_cost_cache_generation, &next));
    s->quantize_band_cost_cache_generation = next;
}
