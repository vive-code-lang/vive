/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_tns.h"

#include "vive_aac_fp_contract.h"

static int AAC_RENAME(vive_apply_tns)(void *spectrum, TemporalNoiseShaping *tns,
                                      IndividualChannelStream *ics, int decode)
{
    uint8_t plan[8 * 4 * 20];
    uint32_t staged[1024], scratch[TNS_MAX_ORDER];
    uint64_t filters, written, copied;
    int fused = 0;
    size_t bytes = sizeof(staged);
#define TNS_FIELD(x) (const uint8_t *)tns->x, sizeof(tns->x)
    if (!vive_aac_tns_plan(TNS_FIELD(n_filt), TNS_FIELD(length), TNS_FIELD(order), TNS_FIELD(direction),
                           (const uint8_t *)ics->swb_offset, ((size_t)ics->num_swb + 1) * sizeof(*ics->swb_offset),
                           ics->num_windows, ics->num_swb, ics->tns_max_bands, ics->max_sfb,
                           HAVE_BIGENDIAN, plan, sizeof(plan), &filters))
        return 0;
    if (!filters)
        return 1;
    fused = vive_aac_fp_contract();
    if (fused < 0)
        return 0;
    for (uint64_t i = 0; i < filters; i++) {
        if (!AAC_RENAME(vive_aac_tns_kernel)(spectrum, bytes, (uint8_t *)staged, bytes,
                                 TNS_FIELD(AAC_RENAME(coef)), plan + i * 20, 20,
                                 (uint8_t *)scratch, sizeof(scratch), decode, fused,
                                 HAVE_BIGENDIAN, &written))
            return 0;
    }
#undef TNS_FIELD
    return vive_aac_tns_publish(plan, sizeof(plan), filters, (const uint8_t *)staged, bytes,
                                spectrum, bytes, &copied);
}
