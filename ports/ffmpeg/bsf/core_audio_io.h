/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bsf_vive.h"

static int vive_core_audio_packet(AVPacket *packet,
                                  bool (*slice)(const uint8_t *, size_t, uint64_t *, uint64_t *))
{
    uint64_t skip, used;
    if (!slice(packet->data, packet->size, &skip, &used))
        return AVERROR_INVALIDDATA;
    if (skip)
        packet->data += skip;
    packet->size = used;
    return 0;
}
