/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_ORDER_ADAPTER_H
#define VIVE_AAC_LAYOUT_ORDER_ADAPTER_H
#include <vive_aac_layout.h>

static int count_channels(uint8_t (*layout)[3], int tags)
{
    uint64_t channels = 0;
    vive_aac_layout_count((const uint8_t *)layout, (size_t)FFMAX(tags, 0) * 3, &channels);
    return channels;
}

static uint64_t sniff_channel_order(uint8_t (*layout)[3], int tags)
{
    uint8_t work[4 * MAX_ELEM_ID * 12];
    uint64_t mask = 0;
    vive_aac_layout_order((uint8_t *)layout, 4 * MAX_ELEM_ID * 3, work, sizeof(work),
                          (const uint8_t *)ff_aac_channel_map, sizeof(ff_aac_channel_map),
                          tags, HAVE_BIGENDIAN, AV_CH_LAYOUT_22POINT2, &mask);
    return mask;
}
#endif
