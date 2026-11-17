/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr_numerics.h>

#if USE_FIXED
#define SBR_DEQUANT_PLANE ff_vive_sbr_dequant_fixed_plane
#define SBR_DEQUANT vive_aac_sbr_dequant_fixed
#else
#define SBR_DEQUANT_PLANE ff_vive_sbr_dequant_float_plane
#define SBR_DEQUANT vive_aac_sbr_dequant_float
#endif

bool SBR_DEQUANT_PLANE(uint64_t handle, uint64_t channel, uint64_t noise, uint64_t paired)
{
    SpectralBandReplication *sbr = (void *)(uintptr_t)handle;
    SBRData *a = &sbr->data[channel], *b = &sbr->data[1];
    uint64_t warnings = 0;
#define SBR_PLANE(field, count, low, high) \
    vive_aac_sbr_dequant_plane(a->bs_freq_res, sizeof(a->bs_freq_res), \
        (const uint8_t *)a->field##_q, sizeof(a->field##_q), \
        paired ? (const uint8_t *)b->field##_q : NULL, paired ? sizeof(b->field##_q) : 0, \
        (uint8_t *)a->field, sizeof(a->field), \
        paired ? (uint8_t *)b->field : NULL, paired ? sizeof(b->field) : 0, \
        count, low, high, a->bs_amp_res, noise, paired, USE_FIXED, HAVE_BIGENDIAN, &warnings)
    bool ok = noise ? SBR_PLANE(noise_facs, a->bs_num_noise, sbr->n_q, 0)
                    : SBR_PLANE(env_facs, a->bs_num_env, sbr->n[0], sbr->n[1]);
#undef SBR_PLANE
    while (warnings--)
        av_log(NULL, AV_LOG_ERROR, "envelope scalefactor overflow in dequant\n");
    return ok;
}

static void sbr_dequant(SpectralBandReplication *sbr, int id_aac)
{
    SBR_DEQUANT((uintptr_t)sbr, id_aac == TYPE_CPE, sbr->bs_coupling);
}
#undef SBR_DEQUANT
#undef SBR_DEQUANT_PLANE
