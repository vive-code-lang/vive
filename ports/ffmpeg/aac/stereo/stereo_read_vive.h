/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_stereo.h"

static int vive_stereo_mode(ChannelElement *cpe, GetBitContext *gb)
{
    const IndividualChannelStream *ics = &cpe->ch[0].ics;
    uint64_t mode, bands;
    if (!vive_aac_stereo_read((uintptr_t)gb, ics->num_window_groups, ics->max_sfb,
                              cpe->max_sfb_ste, cpe->ms_mask, sizeof(cpe->ms_mask), &mode, &bands))
        return 3;
    cpe->max_sfb_ste = bands;
    return mode;
}
