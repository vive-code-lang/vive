/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "coupling_read_vive.h"
#include "vive_aac_fp_contract.h"

#if !USE_FIXED
/* Identify the vector callback selected inside the original libavutil object. */
int avpriv_vive_aac_fmac_profile(const AVFloatDSPContext *dsp);
#endif

static int AAC_RENAME(vive_cce_bands)(SingleChannelElement *target, ChannelElement *cce, int index)
{
    SingleChannelElement *source = &cce->ch[0];
    IndividualChannelStream *ics = &source->ics;
    uint32_t staged[1024];
    int fused = vive_aac_fp_contract();

    if (fused < 0)
        return 0;
    memcpy(staged, target->AAC_RENAME(coeffs), sizeof(staged));
    if (!AAC_RENAME(vive_aac_cce_dependent)((uint8_t *)staged, sizeof(staged),
            (const uint8_t *)source->AAC_RENAME(coeffs), sizeof(source->AAC_RENAME(coeffs)),
            (const uint8_t *)ics->swb_offset, (ics->num_swb+1) * sizeof(*ics->swb_offset),
            ics->group_len, sizeof(ics->group_len), (const uint8_t *)source->band_type,
            sizeof(source->band_type), (const uint8_t *)cce->coup.gain[index],
            sizeof(cce->coup.gain[index]), ics->num_window_groups, ics->max_sfb,
            sizeof(*source->band_type), HAVE_BIGENDIAN, fused))
        return 0;
    memcpy(target->AAC_RENAME(coeffs), staged, sizeof(staged));
    return 1;
}

static int AAC_RENAME(vive_cce_output)(AACDecContext *ac, SingleChannelElement *target,
                                        ChannelElement *cce, int index)
{
    size_t bytes = (1024 << (ac->oc[1].m4ac.sbr == 1)) * sizeof(uint32_t);
    uint32_t staged[2048], gain = av_float2int(cce->coup.gain[index][0]);
    int profile = 0;
#if !USE_FIXED
    profile = avpriv_vive_aac_fmac_profile(ac->fdsp);
    if (profile < 0)
        return 0;
#endif
    memcpy(staged, target->AAC_RENAME(output), bytes);
    if (!AAC_RENAME(vive_aac_cce_span)((uint8_t *)staged, bytes,
            (const uint8_t *)cce->ch[0].AAC_RENAME(output), bytes, gain,
            HAVE_BIGENDIAN, profile & 1, 1))
        return 0;
    memcpy(target->AAC_RENAME(output), staged, bytes);
    return 1;
}
