/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_noise.h"
#if !USE_FIXED
bool ff_vive_aac_noise_root(uint64_t op,uint64_t raw,uint64_t *result)
{
    float x=av_int2float((uint32_t)raw);
    *result=av_float2int(op?cbrtf(x):sqrtf(x));
    return true;
}

#include "vive_aac_noise_profile.h"
#endif

static int AAC_RENAME(vive_noise_window)(AACDecContext *ac,INTFLOAT *dst,int length,INTFLOAT gain)
{
    uint64_t state,power,energy;
#if USE_FIXED
    if(!vive_aac_noise_fixed((uint8_t *)dst,length*sizeof(*dst),(uint32_t)ac->random_state,
                             (uint32_t)gain,HAVE_BIGENDIAN,&state,&power,&energy))
        return AVERROR_INVALIDDATA;
#else
    int profile=avpriv_vive_aac_noise_profile(ac->fdsp);
    if(profile<0 || !vive_aac_noise_float((uint8_t *)dst,length*sizeof(*dst),(uint32_t)ac->random_state,
                         av_float2int(gain),HAVE_BIGENDIAN,profile,&state,&power,&energy))
        return 0;
#endif
    ac->random_state=(int32_t)state;
    return 1;
}

static int AAC_RENAME(vive_apply_pulses)(const Pulse *pulse,SingleChannelElement *sce)
{
    const IndividualChannelStream *ics=&sce->ics;
    INTFLOAT *coeff=sce->AAC_RENAME(coeffs);
#if USE_FIXED
    ViveAACPulse *apply=vive_aac_pulse_fixed;
#else
    ViveAACPulse *apply=vive_aac_pulse_float;
    /* Multiple pulses may target the same coefficient. Restore its original
       word if the typed environment or an exceptional value uses native FP. */
    uint32_t before[4];
    for(int i=0;i<pulse->num_pulse;i++)memcpy(&before[i],coeff+pulse->pos[i],4);
#endif
    if(apply((const uint8_t *)pulse->pos,sizeof(pulse->pos),(const uint8_t *)pulse->amp,sizeof(pulse->amp),
             pulse->num_pulse,(const uint8_t *)ics->swb_offset,(ics->num_swb+1)*sizeof(*ics->swb_offset),
             (const uint8_t *)sce->band_type,sizeof(sce->band_type),sizeof(sce->band_type[0]),
             (const uint8_t *)sce->AAC_RENAME(sf),sizeof(sce->AAC_RENAME(sf)),
             (uint8_t *)coeff,sizeof(sce->AAC_RENAME(coeffs)),HAVE_BIGENDIAN))
        return 1;
#if USE_FIXED
    return AVERROR_INVALIDDATA;
#else
    for(int i=0;i<pulse->num_pulse;i++)memcpy(coeff+pulse->pos[i],&before[i],4);
    return 0;
#endif
}
