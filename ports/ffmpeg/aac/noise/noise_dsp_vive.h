/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_noise.h"

#if USE_FIXED
bool ff_vive_aac_noise_fixed_power(uint64_t job, const uint8_t *src, size_t bytes, uint64_t state, uint64_t *power)
{
    AACDecContext *ac = (void *)(uintptr_t)job;
    ac->random_state = (int32_t)state;
    *power = (uint32_t)ac->fdsp->scalarproduct_fixed((const void *)src, (const void *)src, bytes / sizeof(INTFLOAT));
    return true;
}
#else
bool ff_vive_aac_noise_float_power(uint64_t job, const uint8_t *src, size_t bytes, uint64_t state, uint64_t *power)
{
    AACDecContext *ac = (void *)(uintptr_t)job;
    ac->random_state = (int32_t)state;
    *power = av_float2int(ac->fdsp->scalarproduct_float((const void *)src, (const void *)src, bytes / sizeof(INTFLOAT)));
    return true;
}

bool ff_vive_aac_noise_float_scale(uint64_t job, uint8_t *dst, size_t bytes, uint64_t factor)
{
    AACDecContext *ac = (void *)(uintptr_t)job;
    ac->fdsp->vector_fmul_scalar((void *)dst, (const void *)dst, av_int2float(factor), bytes / sizeof(INTFLOAT));
    return true;
}
#endif

static int AAC_RENAME(vive_noise_window)(AACDecContext *ac, INTFLOAT *dst, int length, INTFLOAT gain)
{
    uint64_t state, power, energy;
#if USE_FIXED
    uint32_t scale = gain;
    bool ok = vive_aac_noise_fixed((uint8_t *)dst, length * sizeof(*dst), (uint32_t)ac->random_state,
                                   scale, HAVE_BIGENDIAN, (uintptr_t)ac, &state, &power, &energy);
#else
    uint32_t scale = av_float2int(gain);
    bool ok = vive_aac_noise_float((uint8_t *)dst, length * sizeof(*dst), (uint32_t)ac->random_state,
                                   scale, HAVE_BIGENDIAN, (uintptr_t)ac, &state, &power, &energy);
#endif
    return ok ? 0 : AVERROR_INVALIDDATA;
}

static int AAC_RENAME(vive_apply_pulses)(const Pulse *pulse, SingleChannelElement *sce, uint8_t *coeff, size_t bytes)
{
    const IndividualChannelStream *ics = &sce->ics;
#if USE_FIXED
    ViveAACPulse *apply = vive_aac_pulse_fixed;
#else
    ViveAACPulse *apply = vive_aac_pulse_float;
#endif
    return apply((const uint8_t *)pulse->pos, sizeof(pulse->pos), (const uint8_t *)pulse->amp, sizeof(pulse->amp),
                 pulse->num_pulse, (const uint8_t *)ics->swb_offset, (ics->num_swb + 1) * sizeof(*ics->swb_offset),
                 (const uint8_t *)sce->band_type, sizeof(sce->band_type), sizeof(sce->band_type[0]),
                 (const uint8_t *)sce->AAC_RENAME(sf), sizeof(sce->AAC_RENAME(sf)),
                 coeff, bytes, HAVE_BIGENDIAN)
           ? 0 : AVERROR_INVALIDDATA;
}
