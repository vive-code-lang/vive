/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_NATIVE_RANGE_H
#define VIVE_VP8_NATIVE_RANGE_H

static av_always_inline size_t vive_vp8_span(const VPXRangeCoder *r)
{
    size_t avail = r->buffer < r->end ? r->end - r->buffer : 0;
    /* VPX refills a full word when one byte remains in the padded AVPacket. */
    return avail + (avail & 1);
}

static av_always_inline void vive_vp8_cursor(VPXRangeCoder *r, uint64_t range,
                                              uint64_t progress, unsigned result_bits)
{
    r->high = progress & 255;
    r->bits = (int64_t)(uint32_t)range - 16;
    r->code_word = range >> 32;
    r->buffer += progress >> (8 + result_bits);
}
#endif
