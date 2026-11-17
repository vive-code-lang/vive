/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "noise_abi.h"
typedef struct {
    AACEncContext *s;
    SingleChannelElement *sce;
    const FFPsyBand *bands;
    uint8_t next[128];
} AACNoiseBand;
static AACNoiseBand *noise_band(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aacpn_statistics(uint64_t ref, uint64_t i, uint64_t *e, uint64_t *t, uint64_t *spread)
{
    const FFPsyBand *b = &noise_band(ref)->bands[i];
    *e = av_float2int(b->energy);
    *t = av_float2int(b->threshold);
    *spread = av_float2int(b->spread);
    return true;
}
bool ff_vive_aacpn_band(uint64_t ref, uint64_t index, uint64_t *book, uint64_t *gain)
{
    const SingleChannelElement *sce = noise_band(ref)->sce;
    *book = sce->band_type[index];
    *gain = sce->sf_idx[index];
    return true;
}
bool ff_vive_aacpn_remove(uint64_t ref, uint64_t prev, uint64_t i, uint64_t *yes)
{
    AACNoiseBand *j = noise_band(ref);
    *yes = ff_sfdelta_can_remove_band(j->sce, j->next, (int)prev, i);
    return true;
}
bool ff_vive_aacpn_energy(uint64_t ref, uint64_t index, uint64_t e)
{
    noise_band(ref)->sce->pns_ener[index] = av_int2float(e);
    return true;
}
bool ff_vive_aacpn_substitute(uint64_t ref, uint64_t index)
{
    noise_band(ref)->sce->band_type[index] = NOISE_BT;
    return true;
}
bool ff_vive_aacpn_log(uint64_t gain, uint64_t *out)
{
    *out = (int)roundf(log2f(av_int2float(gain)) * 2);
    return true;
}
bool ff_vive_aacpn_amplitude(uint64_t gain, uint64_t *out)
{
    *out = av_float2int(-ff_aac_pow2sf_tab[(int)gain + POW_SF2_ZERO]);
    return true;
}
bool ff_vive_aacpn_dot(uint64_t ref, uint64_t size, uint64_t *out)
{
    AACEncContext *s = noise_band(ref)->s;
    *out = av_float2int(s->fdsp->scalarproduct_float(s->scoefs, s->scoefs, size));
    return true;
}
bool ff_vive_aacpn_scale(uint64_t ref, uint64_t size, uint64_t scale)
{
    AACEncContext *s = noise_band(ref)->s;
    s->fdsp->vector_fmul_scalar(s->scoefs, s->scoefs, av_int2float(scale), size);
    return true;
}
bool ff_vive_aacpn_assess(uint64_t ref, uint64_t off, uint64_t i, uint64_t size,
                          uint64_t weight, uint64_t *out)
{
    AACNoiseBand *j = noise_band(ref);
    AACEncContext *s = j->s;
    SingleChannelElement *sce = j->sce;
    float *pow34 = s->scoefs + 3 * 128;
    s->aacdsp.abs_pow34(pow34, sce->coeffs + off, size);
    s->aacdsp.abs_pow34(s->scoefs + 128, s->scoefs, size);
    *out = av_float2int(quantize_band_cost(s, sce->coeffs + off, pow34, size,
                            sce->sf_idx[i], sce->band_alt[i], av_int2float(weight), INFINITY, NULL, NULL));
    return true;
}
static void analyze_noise(AACEncContext *s, AVCodecContext *avctx, SingleChannelElement *sce, const FFPsyBand *bands, int mark)
{
    AACNoiseBand j = { .s = s, .sce = sce, .bands = bands };
    uint64_t seed;
    memcpy(sce->band_alt, sce->band_type, sizeof(sce->band_type));
    if (!mark)
        ff_init_nextband_map(sce, j.next);
    av_assert0(vive_aacpn_analyze((uintptr_t)&j, sce->ics.num_windows, sce->ics.num_swb,
                        avctx->sample_rate, avctx->bit_rate, avctx->ch_layout.nb_channels,
                        !!(avctx->flags & AV_CODEC_FLAG_QSCALE), avctx->cutoff, av_float2int(s->lambda),
                        mark, HAVE_BIGENDIAN, (uint32_t)s->random_state,
                        sce->ics.group_len, sizeof(sce->ics.group_len), sce->ics.swb_sizes, sce->ics.num_swb,
                        sce->zeroes, sizeof(sce->zeroes), sce->can_pns, sizeof(sce->can_pns),
                        (uint8_t *)s->scoefs, 128 * sizeof(float), &seed));
    s->random_state = (int32_t)seed;
}
