/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <aac_sbr_profile.h>

static int sbr_mapping(AACDecContext *ac, SpectralBandReplication *s, SBRData *d, int attack[2])
{
    uint64_t stale;
    if (!vive_aac_sbr_map((uint8_t *)s->e_origmapped, sizeof(s->e_origmapped),
                          (uint8_t *)s->q_mapped, sizeof(s->q_mapped),
                          (uint8_t *)s->s_mapped, sizeof(s->s_mapped),
                          (uint8_t *)d->s_indexmapped, sizeof(d->s_indexmapped),
                          (const uint8_t *)d->env_facs, sizeof(d->env_facs),
                          (const uint8_t *)d->noise_facs, sizeof(d->noise_facs),
                          d->bs_add_harmonic, sizeof(d->bs_add_harmonic),
                          d->bs_freq_res, sizeof(d->bs_freq_res), d->t_env, sizeof(d->t_env),
                          (const uint8_t *)s->f_tablelow, sizeof(s->f_tablelow),
                          (const uint8_t *)s->f_tablehigh, sizeof(s->f_tablehigh),
                          (const uint8_t *)s->f_tablenoise, sizeof(s->f_tablenoise),
                          d->bs_num_env, s->kx[1], s->n[0], s->n[1], s->n_q, d->bs_num_noise,
                          d->t_q[1], d->bs_add_harmonic_flag, (uint32_t)attack[1], sizeof(AAC_FLOAT),
                          HAVE_BIGENDIAN, &stale))
        return AVERROR_INVALIDDATA;
    if (stale) {
        av_log(ac->avctx, AV_LOG_ERROR, "kx != f_table{high,low}[0]. Derived frequency tables were not regenerated.\n");
        sbr_turnoff(s);
        return AVERROR_BUG;
    }
    return 0;
}

typedef struct FFViveSBREnergy {
    SBRDSPContext *dsp;
    INTFLOAT (*high)[40][2];
} FFViveSBREnergy;
SBR_HOST_OPERATION(sum_square, uint64_t band, uint64_t start, uint64_t count, uint64_t *out)
{
    FFViveSBREnergy *e = (FFViveSBREnergy *)(uintptr_t)handle;
    AAC_FLOAT power = e->dsp->sum_square(e->high[band] + start, count);
#if USE_FIXED
    *out = (uint32_t)power.mant | (uint64_t)(uint32_t)power.exp << 32;
#else
    *out = av_float2int(power);
#endif
    return true;
}
static void sbr_env_estimate(AAC_FLOAT (*energy)[48], INTFLOAT high[64][40][2],
                             SpectralBandReplication *s, SBRData *d)
{
    FFViveSBREnergy e = { &s->dsp, high };
    SBR_ROOT(estimate)((uintptr_t)&e, (uint8_t *)energy, 8 * sizeof(*energy),
                       d->t_env, sizeof(d->t_env), d->bs_freq_res, sizeof(d->bs_freq_res),
                       (const uint8_t *)s->f_tablelow, sizeof(s->f_tablelow),
                       (const uint8_t *)s->f_tablehigh, sizeof(s->f_tablehigh),
                       d->bs_num_env, s->kx[1], s->m[1], s->n[0], s->n[1],
                       s->bs_interpol_freq, HAVE_BIGENDIAN);
}
