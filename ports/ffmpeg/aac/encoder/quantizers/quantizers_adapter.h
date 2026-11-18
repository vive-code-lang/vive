/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "quantizers_abi.h"

typedef struct { AACEncContext *s; SingleChannelElement *sce; } AACFastSearch;
static AACFastSearch *fast_search(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacqf_stats(uint64_t ref, uint64_t index, uint64_t *energy, uint64_t *threshold)
{
    AACEncContext *s = fast_search(ref)->s;
    const FFPsyBand *b = &s->psy.ch[s->cur_channel].psy_bands[index];
    *energy = av_float2int(b->energy);
    *threshold = av_float2int(b->threshold);
    return true;
}
bool ff_vive_aacqf_band(uint64_t ref, uint64_t i, uint64_t *book, uint64_t *scale, uint64_t *en, uint64_t *ei)
{
    SingleChannelElement *sce = fast_search(ref)->sce;
    *book = sce->band_type[i];
    *scale = sce->sf_idx[i];
    *en = av_float2int(sce->pns_ener[i]);
    *ei = av_float2int(sce->is_ener[i]);
    return true;
}
bool ff_vive_aacqf_scale(uint64_t ref, uint64_t i, uint64_t scale)
{
    fast_search(ref)->sce->sf_idx[i] = scale;
    return true;
}
bool ff_vive_aacqf_book(uint64_t ref, uint64_t i, uint64_t book)
{
    fast_search(ref)->sce->band_type[i] = book;
    return true;
}
bool ff_vive_aacqf_get_scale(uint64_t ref, uint64_t i, uint64_t *scale)
{
    *scale = fast_search(ref)->sce->sf_idx[i];
    return true;
}
bool ff_vive_aacqf_log(uint64_t bits, uint64_t *result)
{
    *result = av_float2int(log2f(av_int2float(bits)));
    return true;
}
bool ff_vive_aacqf_round(uint64_t bits, uint64_t upward, uint64_t *result)
{
    float f = av_int2float(bits);
    *result = (int)(upward ? ceilf(f) : roundf(f));
    return true;
}
bool ff_vive_aacqf_prepare(uint64_t ref)
{
    AACFastSearch *j = fast_search(ref);
    j->s->aacdsp.abs_pow34(j->s->scoefs, j->sce->coeffs, 1024);
    ff_quantize_band_cost_cache_init(j->s);
    return true;
}
bool ff_vive_aacqf_peak(uint64_t ref, uint64_t pos, uint64_t groups, uint64_t size, uint64_t *value)
{
    AACFastSearch *j = fast_search(ref);
    *value = av_float2int(find_max_val(groups, size, j->s->scoefs + pos));
    return true;
}
bool ff_vive_aacqf_lookup(uint64_t value, uint64_t scale, uint64_t *book)
{
    *book = find_min_book(av_int2float(value), (int)scale);
    return true;
}
bool ff_vive_aacqf_assess(uint64_t ref, uint64_t w, uint64_t g, uint64_t start, uint64_t size,
                          uint64_t scale, uint64_t book, uint64_t *bits, uint64_t *distortion)
{
    AACFastSearch *j = fast_search(ref);
    int n;
    float dist = quantize_band_cost_cached(j->s, w, g, j->sce->coeffs + start, j->s->scoefs + start,
                                           size, scale, book, 1.0f, INFINITY, &n, NULL, 0);
    *bits = n;
    *distortion = av_float2int(dist);
    return true;
}
bool ff_vive_aacqf_delta(uint64_t ref, uint64_t index, uint64_t *bits)
{
    *bits = ff_aac_scalefactor_bits[index];
    return true;
}
static void set_special_band_scalefactors(AACEncContext *s, SingleChannelElement *sce)
{
    AACFastSearch j = { s, sce };
    av_assert0(vive_aacqf_special((uintptr_t)&j, sce->ics.num_windows, sce->ics.num_swb,
                                  sce->ics.group_len, sizeof(sce->ics.group_len),
                                  sce->zeroes, sizeof(sce->zeroes)));
}
static void search_for_quantizers_fast(AVCodecContext *avctx, AACEncContext *s,
                                       SingleChannelElement *sce, const float lambda)
{
    AACFastSearch j = { s, sce };
    uint8_t scratch[3 * 128 * sizeof(float)] = {0};
    int budget = avctx->bit_rate * 1024.0 / avctx->sample_rate / avctx->ch_layout.nb_channels * (lambda / 120.f);
    av_assert0(vive_aacqf_fast((uintptr_t)&j, sce->ics.num_windows, sce->ics.num_swb, FFMIN(5800, budget),
                               sce->ics.group_len, sizeof(sce->ics.group_len), sce->ics.swb_sizes, sce->ics.num_swb,
                               sce->zeroes, sizeof(sce->zeroes), scratch, sizeof(scratch)));
}
