/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TWOLOOP_STATE_H
#define VIVE_AAC_TWOLOOP_STATE_H

typedef struct AACTwoLoop {
    AVCodecContext *avctx;
    AACEncContext *s;
    SingleChannelElement *sce;
} AACTwoLoop;

static inline AACTwoLoop *tl_job(uint64_t job) { return (AACTwoLoop *)(uintptr_t)job; }

bool ff_vive_aactl_get_book(uint64_t job, uint64_t i, uint64_t *book)
{
    *book = tl_job(job)->sce->band_type[i];
    return true;
}
bool ff_vive_aactl_set_book(uint64_t job, uint64_t i, uint64_t book)
{
    tl_job(job)->sce->band_type[i] = (int)book;
    return true;
}

bool ff_vive_aactl_psy(uint64_t job, uint64_t i, uint64_t *energy, uint64_t *threshold,
                       uint64_t *spread)
{
    AACEncContext *s = tl_job(job)->s;
    const FFPsyBand *band = &s->psy.ch[s->cur_channel].psy_bands[i];
    *energy = av_float2int(band->energy);
    *threshold = av_float2int(band->threshold);
    *spread = av_float2int(band->spread);
    return true;
}

bool ff_vive_aactl_book(uint64_t peak, uint64_t scale, uint64_t *book)
{
    *book = find_min_book(av_int2float(peak), (int)scale);
    return true;
}
bool ff_vive_aactl_delta(uint64_t delta, uint64_t *bits)
{
    *bits = ff_aac_scalefactor_bits[delta];
    return true;
}
bool ff_vive_aactl_cost(uint64_t job, uint64_t w, uint64_t g, uint64_t at, uint64_t size,
                        uint64_t scale, uint64_t book, uint64_t *bits, uint64_t *dist,
                        uint64_t *energy)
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
