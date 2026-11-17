/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tns_encoder_abi.h"

typedef struct {
    AACEncContext *s;
    SingleChannelElement *sce;
    double *reflection;
} AACTNSJob;

static AACTNSJob *tns_job(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacet_put(uint64_t ref, uint64_t n, uint64_t value)
{
    put_bits(&tns_job(ref)->s->pb, n, value);
    return true;
}
bool ff_vive_aacet_bands(uint64_t ref, uint64_t w, uint64_t *count)
{
    *count = tns_job(ref)->sce->tns.n_filt[w];
    return true;
}
bool ff_vive_aacet_params(uint64_t ref, uint64_t w, uint64_t f, uint64_t *length, uint64_t *order, uint64_t *dir)
{
    TemporalNoiseShaping *t = &tns_job(ref)->sce->tns;
    *length = t->length[w][f]; *order = t->order[w][f]; *dir = t->direction[w][f];
    return true;
}
bool ff_vive_aacet_index(uint64_t ref, uint64_t w, uint64_t f, uint64_t i, uint64_t *index)
{
    *index = tns_job(ref)->sce->tns.coef_idx[w][f][i];
    return true;
}
bool ff_vive_aacet_set_index(uint64_t ref, uint64_t w, uint64_t f, uint64_t i, uint64_t index)
{
    tns_job(ref)->sce->tns.coef_idx[w][f][i] = index;
    return true;
}
bool ff_vive_aacet_offset(uint64_t ref, uint64_t b, uint64_t *out)
{
    *out = tns_job(ref)->sce->ics.swb_offset[b];
    return true;
}
bool ff_vive_aacet_filter(uint64_t ref, uint64_t w, uint64_t f, uint64_t base, uint64_t count,
                          uint64_t dir, uint64_t order, uint64_t *ok)
{
    SingleChannelElement *sce = tns_job(ref)->sce;
    uint8_t scratch[TNS_MAX_ORDER * sizeof(float)];
    *ok = vive_aacet_kernel((uint8_t *)sce->coeffs, sizeof(sce->coeffs),
                            (const uint8_t *)sce->pcoeffs, sizeof(sce->pcoeffs),
                            (const uint8_t *)sce->tns.coef[w][f], sizeof(sce->tns.coef[w][f]),
                            scratch, sizeof(scratch), base, count, dir, order, HAVE_BIGENDIAN);
    return true;
}
bool ff_vive_aacet_lpc(uint64_t ref, uint64_t w, uint64_t begin, uint64_t size, uint64_t order, uint64_t *gain)
{
    AACTNSJob *job = tns_job(ref);
    *gain = av_double2int(ff_lpc_calc_ref_coefs_f(&job->s->lpc, job->sce->coeffs + w * 128 + begin,
                                                  size, order, job->reflection));
    return true;
}
bool ff_vive_aacet_energy(uint64_t ref, uint64_t band, uint64_t *bits)
{
    AACTNSJob *j = tns_job(ref);
    *bits = av_float2int(j->s->psy.ch[j->s->cur_channel].psy_bands[band].energy);
    return true;
}
bool ff_vive_aacet_n(uint64_t ref, uint64_t w, uint64_t nf)
{
    tns_job(ref)->sce->tns.n_filt[w] = nf;
    return true;
}
bool ff_vive_aacet_assign(uint64_t ref, uint64_t w, uint64_t f, uint64_t dir, uint64_t order, uint64_t length)
{
    TemporalNoiseShaping *t = &tns_job(ref)->sce->tns;
    t->direction[w][f] = dir; t->order[w][f] = order; t->length[w][f] = length;
    return true;
}
bool ff_vive_aacet_reflection(uint64_t ref, uint64_t i, uint64_t *bits)
{
    *bits = av_float2int((float)tns_job(ref)->reflection[i]);
    return true;
}
bool ff_vive_aacet_quant(uint64_t ref, uint64_t w, uint64_t f, uint64_t i, uint64_t idx, uint64_t gain)
{
    TemporalNoiseShaping *t = &tns_job(ref)->sce->tns;
    t->coef_idx[w][f][i] = idx;
    t->coef[w][f][i] = av_int2float(gain);
    return true;
}
bool ff_vive_aacet_publish(uint64_t ref, uint64_t present)
{
    tns_job(ref)->sce->tns.present = present;
    return true;
}
void ff_aac_encode_tns_info(AACEncContext *s, SingleChannelElement *sce)
{
    AACTNSJob j = { s, sce, NULL };
    av_assert0(vive_aacet_encode((uintptr_t)&j, sce->ics.window_sequence[0], sce->ics.num_windows, sce->tns.present));
}
void ff_aac_apply_tns(AACEncContext *s, SingleChannelElement *sce)
{
    AACTNSJob j = { s, sce, NULL };
    av_assert0(vive_aacet_apply((uintptr_t)&j, sce->ics.num_windows, sce->ics.num_swb, sce->ics.max_sfb,
                               sce->ics.tns_max_bands));
}
void ff_aac_search_for_tns(AACEncContext *s, SingleChannelElement *sce)
{
    double reflection[MAX_LPC_ORDER];
    AACTNSJob j = { s, sce, reflection };
    IndividualChannelStream *ics = &sce->ics;
    int short_window = ics->window_sequence[0] == EIGHT_SHORT_SEQUENCE;
    av_assert0(vive_aacet_search((uintptr_t)&j, ics->window_sequence[0], ics->num_windows, ics->num_swb,
                                 ics->max_sfb, ics->tns_max_bands, tns_min_sfb[short_window][s->samplerate_index],
                                 HAVE_BIGENDIAN, (const uint8_t *)ff_tns_tmp2_map[1], 16 * sizeof(float)));
}
