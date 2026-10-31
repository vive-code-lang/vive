/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_scan_float_planes(WavPackEncodeContext *s)
{
    uint64_t header, crc, fields, needed;
    if (!vive_wv_scan_float((uint8_t *)s->samples[0], s->samples_size[0],
                            (uint8_t *)s->samples[1], s->samples_size[1],
                            s->block_samples, s->flags, HAVE_BIGENDIAN, &header, &crc, &fields, &needed))
        return AVERROR_INVALIDDATA;
    s->flags = header;
    s->crc_x = crc;
    s->float_flags = fields & 255;
    s->float_shift = (fields >> 8) & 255;
    s->float_max_exp = (fields >> 16) & 255;
    return needed;
}

static int wv_write_float_extra(WavPackEncodeContext *s, PutByteContext *pb)
{
    uint64_t written;
    int available = bytestream2_get_bytes_left_p(pb);
    if (available < 7)
        return AVERROR_BUFFER_TOO_SMALL;
    if (!vive_wv_pack_extra_float((const uint8_t *)s->orig_l, s->orig_l_size,
                                  (const uint8_t *)s->orig_r, s->orig_r_size,
                                  pb->buffer + 7, (available - 7) & ~1, s->block_samples, s->flags,
                                  s->float_flags, s->float_max_exp, HAVE_BIGENDIAN, &written))
        return AVERROR_BUFFER_TOO_SMALL;
    return written;
}
