/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "quant_abi.h"

typedef struct { AACEncContext *s; SingleChannelElement *sce; int win; } AACBookJob;
static AACBookJob *book_job(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aaceq_band(uint64_t ref, uint64_t index, uint64_t *source, uint64_t *empty, uint64_t *size)
{
    AACBookJob *j = book_job(ref);
    *source = j->sce->band_type[index];
    *empty = j->sce->zeroes[index];
    *size = j->sce->ics.swb_sizes[index - j->win * 16];
    return true;
}

bool ff_vive_aaceq_spectral_bits(uint64_t ref, uint64_t start, uint64_t size, uint64_t index,
                                 uint64_t book, uint64_t *bits)
{
    AACBookJob *j = book_job(ref);
    *bits = quantize_band_cost_bits(j->s, &j->sce->coeffs[start], &j->s->scoefs[start],
                                    size, j->sce->sf_idx[index], book, 0, INFINITY, NULL, NULL);
    return true;
}

bool ff_vive_aaceq_put(uint64_t ref, uint64_t n, uint64_t value)
{
    put_bits(&book_job(ref)->s->pb, n, value);
    return true;
}

bool ff_vive_aaceq_assign(uint64_t ref, uint64_t index, uint64_t book, uint64_t empty)
{
    SingleChannelElement *sce = book_job(ref)->sce;
    sce->band_type[index] = book;
    sce->zeroes[index] = empty;
    return true;
}

static void codebook_trellis_rate(AACEncContext *s, SingleChannelElement *sce,
                                  int win, int group_len, const float lambda)
{
    uint8_t path[120 * 15 * 8], stack[120 * 2];
    AACBookJob j = { s, sce, win };
    s->aacdsp.abs_pow34(s->scoefs, sce->coeffs, 1024);
    av_assert0(vive_aaceq_sections((uintptr_t)&j, win, group_len, sce->ics.num_windows, sce->ics.max_sfb,
                                   path, sizeof(path), stack, sizeof(stack)));
}
