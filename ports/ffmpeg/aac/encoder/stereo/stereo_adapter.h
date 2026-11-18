/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "stereo_abi.h"
typedef struct {
    AACEncContext *s;
    ChannelElement *cpe;
    uint8_t next[2][128];
} AACMidSide;

static AACMidSide *mid_side(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacms_band(uint64_t ref, uint64_t i, uint64_t *ab, uint64_t *bb, uint64_t *ag, uint64_t *bg)
{
    SingleChannelElement *ch = mid_side(ref)->cpe->ch;
    *ab = ch[0].band_type[i];
    *bb = ch[1].band_type[i];
    *ag = ch[0].sf_idx[i];
    *bg = ch[1].sf_idx[i];
    return true;
}
bool ff_vive_aacms_replace(uint64_t ref, uint64_t i, uint64_t prev_a, uint64_t prev_b,
                           uint64_t gain_a, uint64_t gain_b, uint64_t *ok)
{
    AACMidSide *j = mid_side(ref);
    *ok = ff_sfdelta_can_replace(&j->cpe->ch[0], j->next[0], prev_a, gain_a, i) &&
          ff_sfdelta_can_replace(&j->cpe->ch[1], j->next[1], prev_b, gain_b, i);
    return true;
}
bool ff_vive_aacms_book(uint64_t mx, uint64_t gain, uint64_t *book)
{
    *book = find_min_book(av_int2float(mx), gain);
    return true;
}
bool ff_vive_aacms_prepare(uint64_t ref, uint64_t pos, uint64_t n, uint64_t costs,
                           uint64_t *peak_mid, uint64_t *peak_side)
{
    AACMidSide *j = mid_side(ref);
    AACEncContext *s = j->s;
    float *left = j->cpe->ch[0].coeffs + pos, *right = j->cpe->ch[1].coeffs + pos;
    float *mid = s->scoefs, *side = mid + 128;
    size_t bytes = n * sizeof(float);
    if (!vive_aacms_pair((const uint8_t *)left, bytes, (const uint8_t *)right, bytes,
                         (uint8_t *)mid, bytes, (uint8_t *)side, bytes, n, HAVE_BIGENDIAN))
        return false;
    s->aacdsp.abs_pow34(mid + 4 * 128, mid, n);
    s->aacdsp.abs_pow34(mid + 5 * 128, side, n);
    if (!costs)
        return vive_aacms_peak((const uint8_t *)(mid + 4 * 128), bytes,
                               (const uint8_t *)(mid + 5 * 128), bytes, n, HAVE_BIGENDIAN,
                               peak_mid, peak_side);
    s->aacdsp.abs_pow34(mid + 2 * 128, left, n);
    s->aacdsp.abs_pow34(mid + 3 * 128, right, n);
    *peak_mid = *peak_side = 0;
    return true;
}
bool ff_vive_aacms_thresholds(uint64_t ref, uint64_t i, uint64_t *left, uint64_t *right)
{
    AACEncContext *s = mid_side(ref)->s;
    *left = av_float2int(s->psy.ch[s->cur_channel].psy_bands[i].threshold);
    *right = av_float2int(s->psy.ch[s->cur_channel + 1].psy_bands[i].threshold);
    return true;
}
bool ff_vive_aacms_cost(uint64_t ref, uint64_t plane, uint64_t pos, uint64_t n, uint64_t sf,
                        uint64_t book, uint64_t lambda, uint64_t *cost, uint64_t *nbits)
{
    AACMidSide *j = mid_side(ref);
    int bits;
    float *coeffs = plane < 2 ? j->cpe->ch[plane].coeffs + pos : j->s->scoefs + (plane - 2) * 128;
    float *scaled = j->s->scoefs + (plane + 2) * 128;
    *cost = av_float2int(quantize_band_cost(j->s, coeffs, scaled, n, sf, book,
                                            av_int2float(lambda), INFINITY, &bits, NULL));
    *nbits = bits;
    return true;
}
bool ff_vive_aacms_select(uint64_t ref, uint64_t i, uint64_t a, uint64_t b, uint64_t ga, uint64_t gb)
{
    SingleChannelElement *ch = mid_side(ref)->cpe->ch;
    ch[0].band_type[i] = a;
    ch[1].band_type[i] = b;
    ch[0].sf_idx[i] = ga;
    ch[1].sf_idx[i] = gb;
    return true;
}
static void search_for_ms(AACEncContext *s, ChannelElement *cpe)
{
    AACMidSide j = { .s = s, .cpe = cpe };
    SingleChannelElement *ch = cpe->ch;
    if (cpe->common_window) {
        ff_init_nextband_map(&ch[0], j.next[0]);
        ff_init_nextband_map(&ch[1], j.next[1]);
    }
    av_assert0(vive_aacms_search((uintptr_t)&j, cpe->common_window, ch[0].ics.num_windows,
                ch[0].ics.num_swb, av_float2int(s->lambda), ch[0].ics.group_len,
                sizeof(ch[0].ics.group_len), ch[0].ics.swb_sizes, ch[0].ics.num_swb,
                cpe->is_mask, sizeof(cpe->is_mask), ch[0].zeroes, sizeof(ch[0].zeroes),
                ch[1].zeroes, sizeof(ch[1].zeroes), cpe->ms_mask, sizeof(cpe->ms_mask)));
}
