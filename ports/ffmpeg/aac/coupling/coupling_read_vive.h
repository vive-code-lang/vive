/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_COUPLING_READ_H
#define VIVE_AAC_COUPLING_READ_H
#include "vive_aac_coupling.h"

static int AAC_RENAME(vive_cce_header)(GetBitContext *gb, ChannelCoupling *coup,
                                       int *gains, int *sign, INTFLOAT *scale)
{
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    uint64_t end, point, count, total, signed_gain, raw_scale;

    if (!vive_aac_cce_header(gb->buffer, (gb->size_in_bits+7)/8 + AV_INPUT_BUFFER_PADDING_SIZE,
            get_bits_count(gb), cap, (uint8_t *)coup->type, sizeof(coup->type),
            (uint8_t *)coup->id_select, sizeof(coup->id_select), (uint8_t *)coup->ch_select,
            sizeof(coup->ch_select), sizeof(coup->type[0]), HAVE_BIGENDIAN,
            &end, &point, &count, &total, &signed_gain, &raw_scale))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)end - get_bits_count(gb));
    coup->coupling_point = point;
    coup->num_coupled = count;
    *gains = total;
    *sign = signed_gain;
#if USE_FIXED
    *scale = raw_scale;
#else
    *scale = cce_scale[raw_scale];
#endif
    return 0;
}
#endif
