/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg 8.1.1 libavcodec/h264_cavlc.c.
 * Copyright (c) 2003 Michael Niedermayer. */
#ifndef VIVE_H264_ENTROPY_ADAPTER_H
#define VIVE_H264_ENTROPY_ADAPTER_H
#include "vive_h264_entropy.h"
#include "../h26x/bit_context.h"

typedef struct FFViveCavlcBlock {
    const H264Context *h;
    H264SliceContext *sl;
    GetBitContext *gb;
    int n, total;
} FFViveCavlcBlock;

bool ff_vive_cavlc_token(uint64_t opaque, uint64_t bit, uint64_t total, uint64_t context, uint64_t trailing)
{
    FFViveCavlcBlock *b = (FFViveCavlcBlock *)(uintptr_t)opaque;
#ifdef TRACE
    if (context != UINT64_MAX) {
        int n = b->n < LUMA_DC_BLOCK_INDEX ? b->n : (b->n - LUMA_DC_BLOCK_INDEX) * 16;
        ff_tlog(b->h->avctx, "pred_nnz L%X T%X n%d s%d P%X\n", b->sl->non_zero_count_cache[scan8[n]-1],
                b->sl->non_zero_count_cache[scan8[n]-8], n, scan8[n], (unsigned)context);
    }
#endif
    ff_vive_h26x_at(b->gb, bit);
    b->total = (int)total;
    b->sl->non_zero_count_cache[scan8[b->n]] = total;
    if (trailing != UINT64_MAX)
        ff_tlog(b->h->avctx, "trailing:%d, total:%d\n", (int)trailing, (int)total);
    return true;
}

static int ff_vive_decode_cavlc_block(FFViveCavlcBlock *b, FFViveH26xBits src,
                                      int16_t *block, const uint8_t *scan, size_t scan_size,
                                      int origin, const uint32_t *qmul, int maximum, int capacity)
{
    const H264Context *h = b->h;
    H264SliceContext *sl = b->sl;
    uint8_t levels[16 * sizeof(int32_t)];
    uint64_t next, diagnostic;
    unsigned left = 0, top = 0;
    if (maximum > 8) {
        int n = b->n < LUMA_DC_BLOCK_INDEX ? b->n : (b->n - LUMA_DC_BLOCK_INDEX) * 16;
        left = sl->non_zero_count_cache[scan8[n] - 1];
        top  = sl->non_zero_count_cache[scan8[n] - 8];
    }
    if (!vive_h264_registered_coefficients(src.data, src.bytes, scan, scan_size,
                (const uint8_t *)qmul, qmul ? capacity * sizeof(*qmul) : 0,
                (uint8_t *)block, capacity * sizeof(*block) << h->pixel_shift,
                levels, sizeof(levels), (uintptr_t)b, src.pos, origin, maximum,
                left, top, h->pixel_shift, HAVE_BIGENDIAN, &next, &diagnostic))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(b->gb, next);
    switch (diagnostic) {
    case 0:
        return 0;
    case 1:
        av_log(h->avctx, AV_LOG_ERROR, "corrupted macroblock %d %d (total_coeff=%d)\n",
               sl->mb_x, sl->mb_y, b->total);
        return -1;
    case 2:
    case 3:
        av_log(h->avctx, AV_LOG_ERROR, "Invalid level prefix\n");
        return diagnostic == 2 ? -1 : AVERROR_INVALIDDATA;
    case 4:
        av_log(h->avctx, AV_LOG_ERROR, "negative number of zero coeffs at %d %d\n", sl->mb_x, sl->mb_y);
        return -1;
    default:
        return AVERROR_INVALIDDATA;
    }
}

static int vive_decode_residual(const H264Context *h, H264SliceContext *sl,
                                GetBitContext *gb, int16_t *block, int n,
                                const uint8_t *scan, const uint32_t *qmul,
                                int maximum, int capacity)
{
    FFViveCavlcBlock b = { h, sl, gb, n };
    FFViveH26xBits src = ff_vive_h26x_bits(gb);
    int origin = maximum == 15 ? 1 : maximum == 16 && capacity == 64 ? 16 * (n & 3) : 0;
    int scan_size = maximum == 16 && capacity == 64 ? 64 : maximum + origin;
    if (h->pkt.rbsp.rbsp_buffer) {
        uintptr_t offset = (uintptr_t)src.data - (uintptr_t)h->pkt.rbsp.rbsp_buffer;
        size_t size = h->pkt.rbsp.rbsp_buffer_alloc_size;
        if (offset <= size)
            src.bytes = size - offset;
    }
    return ff_vive_decode_cavlc_block(&b, src, block, scan - origin, scan_size,
                                      origin, qmul, maximum, capacity);
}
#endif
