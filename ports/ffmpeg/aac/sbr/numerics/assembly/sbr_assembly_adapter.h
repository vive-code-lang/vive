/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr_assembly.h>

#if USE_FIXED
#define SBR_GAIN ff_vive_sbr_assembly_gain_fixed
#define SBR_NOISE ff_vive_sbr_assembly_noise_fixed
#define SBR_ASSEMBLE vive_aac_sbr_assemble_fixed

bool ff_vive_sbr_assembly_overflow(uint64_t first, uint64_t second, uint64_t count)
{
    if (count == 2)
        av_log(NULL, AV_LOG_ERROR, "Overflow in sbr_hf_assemble, shift=%d,%d\n",
               (int32_t)first, (int32_t)second);
    else
        av_log(NULL, AV_LOG_ERROR, "Overflow in sbr_hf_assemble, shift=%d\n", (int32_t)first);
    return true;
}
#else
#define SBR_GAIN ff_vive_sbr_assembly_gain_float
#define SBR_NOISE ff_vive_sbr_assembly_noise_float
#define SBR_ASSEMBLE vive_aac_sbr_assemble_float
#endif

typedef struct SBRAssemblyDSP {
    const SBRDSPContext *dsp;
    const INTFLOAT (*high)[40][2];
} SBRAssemblyDSP;

bool SBR_GAIN(uint64_t handle, uint8_t *out, size_t out_size, const uint8_t *gain, size_t gain_size,
              uint64_t kx, uint64_t bands, uint64_t source)
{
    const SBRAssemblyDSP *job = (const void *)(uintptr_t)handle;
    job->dsp->hf_g_filt((INTFLOAT (*)[2])out, job->high + kx,
                         (const AAC_FLOAT *)gain, bands, source);
    return true;
}

bool SBR_NOISE(uint64_t handle, uint8_t *out, size_t out_size,
               const uint8_t *tone, size_t tone_size, const uint8_t *noise, size_t noise_size,
               uint64_t index, uint64_t phase, uint64_t kx, uint64_t bands)
{
    const SBRAssemblyDSP *job = (const void *)(uintptr_t)handle;
    job->dsp->hf_apply_noise[phase]((INTFLOAT (*)[2])out, (const AAC_FLOAT *)tone,
                                    (const AAC_FLOAT *)noise, index, kx, bands);
    return true;
}

static void sbr_hf_assemble(INTFLOAT out[38][64][2], const INTFLOAT high[64][40][2],
                            SpectralBandReplication *sbr, SBRData *ch, const int attack[2])
{
    SBRAssemblyDSP job = { &sbr->dsp, high };
    LOCAL_ALIGNED_16(AAC_FLOAT, gwork, [48]);
    LOCAL_ALIGNED_16(AAC_FLOAT, qwork, [48]);
    uint64_t index, phase;
    if (SBR_ASSEMBLE((uintptr_t)&job, (uint8_t *)out, 38 * sizeof(*out),
                     (uint8_t *)ch->g_temp, sizeof(ch->g_temp),
                     (uint8_t *)ch->q_temp, sizeof(ch->q_temp),
                     (uint8_t *)gwork, 48 * sizeof(*gwork), (uint8_t *)qwork, 48 * sizeof(*qwork),
                     (const uint8_t *)sbr->gain, sizeof(sbr->gain),
                     (const uint8_t *)sbr->q_m, sizeof(sbr->q_m),
                     (const uint8_t *)sbr->s_m, sizeof(sbr->s_m),
                     ch->t_env, sizeof(ch->t_env), ch->bs_num_env, ch->t_env_num_env_old,
                     sbr->bs_smoothing_mode, sbr->reset, sbr->kx[1], sbr->m[1],
                     attack[0], attack[1], ch->f_indexnoise, ch->f_indexsine, HAVE_BIGENDIAN,
                     &index, &phase)) {
        ch->f_indexnoise = index;
        ch->f_indexsine  = phase;
    }
}

#undef SBR_ASSEMBLE
#undef SBR_NOISE
#undef SBR_GAIN
