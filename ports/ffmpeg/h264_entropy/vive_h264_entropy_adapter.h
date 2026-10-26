/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg 8.1.1 libavcodec/h264_cavlc.c.
 * Copyright (c) 2003 Michael Niedermayer.
 * Included in the FFmpeg CAVLC translation unit after pred_non_zero_count().
 * FFmpeg supplies neighbor, scan and quantizer metadata and owns both views. */
#include "vive_h264_entropy.h"
static int vive_decode_residual(const H264Context *h, H264SliceContext *sl,
                                GetBitContext *gb, int16_t *block, int n,
                                const uint8_t *scan, const uint32_t *qmul,
                                int max_coeff, int capacity)
{
    const int start = get_bits_count(gb), limit = gb->size_in_bits;
    const int nc = max_coeff == 4 ? -1 : max_coeff == 8 ? -2 :
        pred_non_zero_count(h, sl, n >= LUMA_DC_BLOCK_INDEX ? (n - LUMA_DC_BLOCK_INDEX) * 16 : n);
    uint8_t raw[68];
    uint64_t next, total;
    if (start < 0 || start > limit ||
        !vive_h264_cavlc(gb->buffer, ((size_t)limit + 7) / 8, start, limit, nc, max_coeff,
                         raw, sizeof raw, &next) ||
        !vive_h264_cavlc_apply(raw, sizeof raw, scan, max_coeff,
                               (const uint8_t *)qmul, qmul ? (size_t)capacity * sizeof(*qmul) : 0,
                               (uint8_t *)block, (size_t)capacity * sizeof(*block) << h->pixel_shift,
                               max_coeff, h->pixel_shift, HAVE_BIGENDIAN, &total)) {
        av_log(h->avctx, AV_LOG_ERROR, "checked H.264 CAVLC block rejected at bit %d\n", start);
        return AVERROR_INVALIDDATA;
    }
    skip_bits_long(gb, (int)next - start);
    sl->non_zero_count_cache[scan8[n]] = total;
    return 0;
}
