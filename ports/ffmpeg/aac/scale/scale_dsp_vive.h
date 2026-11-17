/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_scale.h"

static int AAC_RENAME(vive_dequant)(SingleChannelElement *sce)
{
    return vive_aac_scale_dequant((const uint8_t *)sce->band_type, sizeof(sce->band_type),
                                  (const uint8_t *)sce->sfo, sizeof(sce->sfo),
                                  (uint8_t *)sce->AAC_RENAME(sf), sizeof(sce->AAC_RENAME(sf)),
                                  sce->ics.num_window_groups * sce->ics.max_sfb,
                                  sizeof(sce->band_type[0]), HAVE_BIGENDIAN, USE_FIXED);
}
