/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_STATE_H
#define VIVE_AAC_TWOLOOP_STATE_H

typedef struct AACTwoLoop {
    AVCodecContext *avctx;
    AACEncContext *s;
    SingleChannelElement *sce;
    uint8_t nextband[128];
} AACTwoLoop;

static inline AACTwoLoop *tl_job(uint64_t job) { return (AACTwoLoop *)(uintptr_t)job; }
#define TL_LEAF(name, ...) \
    bool ff_vive_aactl_##name(__VA_ARGS__); bool ff_vive_aactl_##name(__VA_ARGS__)
#define TL_BAND_GET(name, expression) \
    TL_LEAF(name, uint64_t job, uint64_t i, uint64_t *v) \
    { *v = tl_job(job)->sce->expression; return true; }

TL_BAND_GET(group, ics.group_len[i])
TL_BAND_GET(width, ics.swb_sizes[i])
TL_BAND_GET(offset, ics.swb_offset[i])
TL_BAND_GET(zero, zeroes[i])
TL_BAND_GET(scale, sf_idx[i])
TL_BAND_GET(get_book, band_type[i])
TL_BAND_GET(can_pns, can_pns[i])
#undef TL_BAND_GET

#define TL_BAND_SET(name, field) \
    TL_LEAF(name, uint64_t job, uint64_t i, uint64_t v) \
    { tl_job(job)->sce->field[i] = (int)v; return true; }
TL_BAND_SET(set_zero,zeroes)
TL_BAND_SET(set_scale,sf_idx)
TL_BAND_SET(set_book,band_type)
#undef TL_BAND_SET

TL_LEAF(psy, uint64_t job, uint64_t i, uint64_t *energy, uint64_t *threshold, uint64_t *spread)
{
    AACEncContext *s = tl_job(job)->s;
    const FFPsyBand *band = &s->psy.ch[s->cur_channel].psy_bands[i];
    *energy = av_float2int(band->energy);
    *threshold = av_float2int(band->threshold);
    *spread = av_float2int(band->spread);
    return true;
}

TL_LEAF(book, uint64_t peak, uint64_t scale, uint64_t *book)
{
    *book = find_min_book(av_int2float(peak), (int)scale);
    return true;
}
TL_LEAF(delta, uint64_t delta, uint64_t *bits)
{
    *bits = ff_aac_scalefactor_bits[delta];
    return true;
}
TL_LEAF(cost, uint64_t job, uint64_t w, uint64_t g, uint64_t at, uint64_t size,
        uint64_t scale, uint64_t book, uint64_t *bits, uint64_t *dist, uint64_t *energy)
{
    AACTwoLoop *j = tl_job(job);
    int n;
    float qenergy;
    float value = quantize_band_cost_cached(j->s, w, g, j->sce->coeffs + at,
                                            j->s->scoefs + at, size, scale, book,
                                            1.0f, INFINITY, &n, &qenergy, 0);
    *bits = n;
    *dist = av_float2int(value);
    *energy = av_float2int(qenergy);
    return true;
}
#endif
