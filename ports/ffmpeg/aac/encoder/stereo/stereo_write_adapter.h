/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "stereo_abi.h"

static void apply_stereo_bands(ChannelElement *cpe, int intensity)
{
    SingleChannelElement *ch = cpe->ch;
    const IndividualChannelStream *ics = &ch[0].ics;
    av_assert0(vive_aacms_apply(cpe->common_window, ics->num_windows, ics->num_swb, intensity,
                        sizeof(ch[0].band_type[0]), HAVE_BIGENDIAN,
                        ics->group_len, sizeof(ics->group_len), ics->swb_sizes, ics->num_swb,
                        cpe->is_mask, sizeof(cpe->is_mask), cpe->ms_mask, sizeof(cpe->ms_mask),
                        (const uint8_t *)ch[0].band_type, sizeof(ch[0].band_type),
                        (const uint8_t *)ch[1].band_type, sizeof(ch[1].band_type),
                        (const uint8_t *)ch[0].is_ener, sizeof(ch[0].is_ener),
                        (uint8_t *)ch[0].coeffs, sizeof(ch[0].coeffs),
                        (uint8_t *)ch[1].coeffs, sizeof(ch[1].coeffs)));
}
