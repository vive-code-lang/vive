/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_scan_int_planes(WavPackEncodeContext *s, int wide)
{
    uint64_t flags, crc, fields;
    if (!vive_wv_scan_integer((uint8_t *)s->samples[0], s->samples_size[0],
                              (uint8_t *)s->samples[1], s->samples_size[1],
                              s->block_samples, s->flags, wide, HAVE_BIGENDIAN, s->crc_x,
                              &flags, &crc, &fields))
        return AVERROR_INVALIDDATA;
    s->flags = flags;
    s->crc_x = crc;
    s->int32_sent_bits = fields & 255;
    s->int32_zeros = (fields >> 8) & 255;
    s->int32_ones = (fields >> 16) & 255;
    s->int32_dups = (fields >> 24) & 255;
    return s->int32_sent_bits;
}
