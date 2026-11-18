/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_tns.h"

static bool AAC_RENAME(vive_apply_tns)(void *spectrum, TemporalNoiseShaping *tns,
                                       IndividualChannelStream *ics, int decode)
{
    uint32_t scratch[2 * TNS_MAX_ORDER];
#define TNS_FIELD(x) (const uint8_t *)tns->x, sizeof(tns->x)
    return AAC_RENAME(vive_aac_tns_filter)(spectrum, 1024 * sizeof(uint32_t), TNS_FIELD(n_filt),
            TNS_FIELD(length), TNS_FIELD(order), TNS_FIELD(direction),
            (const uint8_t *)ics->swb_offset, (ics->num_swb + 1) * sizeof(*ics->swb_offset),
            TNS_FIELD(AAC_RENAME(coef)), (uint8_t *)scratch, sizeof(scratch), ics->num_windows,
            ics->num_swb, ics->tns_max_bands, ics->max_sfb, decode, HAVE_BIGENDIAN);
#undef TNS_FIELD
}
