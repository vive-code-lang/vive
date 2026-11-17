/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_quant_state.h"
#include "libavutil/avassert.h"

static inline void ff_init_nextband_map(const SingleChannelElement *sce, uint8_t *nextband)
{
    av_assert0(vive_aacq_nextbands(nextband, 128, sce->ics.group_len, sizeof(sce->ics.group_len),
        sce->zeroes, sizeof(sce->zeroes), (const uint8_t *)sce->band_type, sizeof(sce->band_type),
        sce->ics.num_windows, sce->ics.num_swb, sizeof(sce->band_type[0]), HAVE_BIGENDIAN));
}

static inline void ff_nextband_remove(uint8_t *nextband, int prevband, int band)
{
    av_assert0(vive_aacq_unlink_band(nextband, 128, prevband, band));
}

static inline int ff_sfdelta_can_remove_band(const SingleChannelElement *sce,
                                             const uint8_t *nextband, int previous, int band)
{
    uint64_t allowed;
    av_assert0(vive_aacq_remove_allowed((const uint8_t *)sce->sf_idx, sizeof(sce->sf_idx),
                                       nextband, 128, previous, band, HAVE_BIGENDIAN, &allowed));
    return allowed;
}

static inline int ff_sfdelta_can_replace(const SingleChannelElement *sce, const uint8_t *nextband,
                                         int previous, int proposed, int band)
{
    uint64_t allowed;
    av_assert0(vive_aacq_replace_allowed((const uint8_t *)sce->sf_idx, sizeof(sce->sf_idx),
                                        nextband, 128, previous, proposed, band, HAVE_BIGENDIAN, &allowed));
    return allowed;
}
