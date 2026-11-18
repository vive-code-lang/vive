/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "intensity_abi.h"

typedef struct {
    AACEncContext *s;
    ChannelElement *cpe;
    uint8_t next[128];
} AACIntensity;

static AACIntensity *intensity(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacei_band(uint64_t ref, uint64_t w, uint64_t g, uint64_t *size, uint64_t *left,
                        uint64_t *right, uint64_t *lz, uint64_t *rz, uint64_t *scale)
{
    ChannelElement *c = intensity(ref)->cpe;
    unsigned i = w * 16 + g;
    *size = c->ch[0].ics.swb_sizes[g];
    *left = c->ch[0].band_type[i];
    *right = c->ch[1].band_type[i];
    *lz = c->ch[0].zeroes[i];
    *rz = c->ch[1].zeroes[i];
    *scale = c->ch[1].sf_idx[i];
    return true;
}

bool ff_vive_aacei_remove(uint64_t ref, uint64_t prev, uint64_t i, uint64_t *yes)
{
    AACIntensity *j = intensity(ref);
    *yes = ff_sfdelta_can_remove_band(&j->cpe->ch[1], j->next, (int)prev, i);
    return true;
}

bool ff_vive_aacei_energies(uint64_t ref, uint64_t start, uint64_t w, uint64_t group, uint64_t size,
                            uint64_t *e0, uint64_t *e1, uint64_t *sum, uint64_t *diff)
{
    ChannelElement *c = intensity(ref)->cpe;
    return vive_aacei_energy((const uint8_t *)c->ch[0].coeffs, sizeof(c->ch[0].coeffs),
                             (const uint8_t *)c->ch[1].coeffs, sizeof(c->ch[1].coeffs),
                             start, w, group, size, HAVE_BIGENDIAN,
                             e0, e1, sum, diff);
}

bool ff_vive_aacei_cost(uint64_t ref, uint64_t start, uint64_t w, uint64_t lane, uint64_t g,
                        uint64_t left_energy, uint64_t right_energy, uint64_t combined,
                        uint64_t negative, uint64_t *lc, uint64_t *rc, uint64_t *mc, uint64_t *err)
{
    AACIntensity *j = intensity(ref);
    AACEncContext *s = j->s;
    SingleChannelElement *ch = j->cpe->ch;
    int size = ch[0].ics.swb_sizes[g];
    int at = start + (w + lane) * 128, band = w * 16 + g, psy = (w + lane) * 16 + g;
    const float *l = ch[0].coeffs + at, *r = ch[1].coeffs + at;
    float *l34 = s->scoefs, *r34 = s->scoefs + 256, *is = s->scoefs + 512, *i34 = s->scoefs + 768;
    int sf = FFMAX(1, ch[0].sf_idx[band] - 4);
    float thr0 = s->psy.ch[s->cur_channel].psy_bands[psy].threshold;
    float thr1 = s->psy.ch[s->cur_channel + 1].psy_bands[psy].threshold;
    float scale = s->lambda / FFMIN(thr0, thr1);
    av_assert0(vive_aacei_mix((const uint8_t *)ch[0].coeffs, sizeof(ch[0].coeffs),
                              (const uint8_t *)ch[1].coeffs, sizeof(ch[1].coeffs), (uint8_t *)is,
                              size * sizeof(*is), at, size, negative, left_energy, combined, HAVE_BIGENDIAN));
    s->aacdsp.abs_pow34(l34, l, size);
    s->aacdsp.abs_pow34(r34, r, size);
    s->aacdsp.abs_pow34(i34, is, size);
    int book = find_min_book(find_max_val(1, size, i34), sf);
    *lc = av_float2int(quantize_band_cost(s, l, l34, size, ch[0].sf_idx[band], ch[0].band_type[band],
                                          s->lambda / thr0, INFINITY, NULL, NULL));
    *rc = av_float2int(quantize_band_cost(s, r, r34, ch[1].ics.swb_sizes[g], ch[1].sf_idx[band],
                                          ch[1].band_type[band], s->lambda / thr1, INFINITY, NULL, NULL));
    *mc = av_float2int(quantize_band_cost(s, is, i34, size, sf, book, scale, INFINITY, NULL, NULL));
    return vive_aacei_error((const uint8_t *)l34, size * sizeof(float),
                            (const uint8_t *)r34, size * sizeof(float),
                            (const uint8_t *)i34, size * sizeof(float), size, negative, left_energy,
                            right_energy, av_float2int(scale), HAVE_BIGENDIAN, err);
}

bool ff_vive_aacei_assign(uint64_t ref, uint64_t index, uint64_t book, uint64_t toggle,
                          uint64_t e0, uint64_t e1, uint64_t ec)
{
    ChannelElement *c = intensity(ref)->cpe;
    c->is_mask[index] = 1;
    c->ms_mask[index] = toggle;
    c->ch[1].band_type[index] = book;
    c->ch[0].is_ener[index] = sqrt(av_int2float(e0) / av_int2float(ec));
    c->ch[1].is_ener[index] = av_int2float(e0) / av_int2float(e1);
    return true;
}

bool ff_vive_aacei_mode(uint64_t ref, uint64_t present)
{
    intensity(ref)->cpe->is_mode = present;
    return true;
}

void ff_aac_search_for_is(AACEncContext *s, AVCodecContext *avctx, ChannelElement *cpe)
{
    if (!cpe->common_window)
        return;
    AACIntensity j = { .s = s, .cpe = cpe };
    ff_init_nextband_map(&cpe->ch[1], j.next);
    IndividualChannelStream *ics = &cpe->ch[0].ics;
    av_assert0(vive_aacei_search((uintptr_t)&j, ics->num_windows, ics->num_swb, avctx->sample_rate,
                                 av_float2int(s->lambda), ics->group_len, sizeof(ics->group_len)));
}
