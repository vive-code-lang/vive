/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_encode_exports.h"

static int wv_write_integer_extra(WavPackEncodeContext *s, PutByteContext *pb)
{
    uint64_t written;
    int available = bytestream2_get_bytes_left_p(pb);
    if (available < 7)
        return AVERROR_BUFFER_TOO_SMALL;
    if (!vive_wv_pack_extra_integer((const uint8_t *)s->orig_l, s->orig_l_size,
                                    (const uint8_t *)s->orig_r, s->orig_r_size,
                                    pb->buffer + 7, (available - 7) & ~1, s->block_samples, s->flags,
                                    s->int32_sent_bits, s->int32_zeros + s->int32_ones + s->int32_dups,
                                    HAVE_BIGENDIAN, &written))
        return AVERROR_BUFFER_TOO_SMALL;
    return written;
}
