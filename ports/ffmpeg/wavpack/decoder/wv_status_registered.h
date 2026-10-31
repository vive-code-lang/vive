/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_decode_status.h"

bool ff_vive_wv_reset_fields(uint64_t frame, uint64_t value)
{
    WavpackFrameContext *s = (void *)(uintptr_t)frame;
    s->extra_bits = s->and = s->or = s->shift = s->got_extra_bits = value;
    s->extra_extent = value;
    return true;
}

bool ff_vive_wv_decode_log(uint64_t frame, uint64_t event, uint64_t first, uint64_t second)
{
    WavpackFrameContext *s = (void *)(uintptr_t)frame;
    switch (event) {
    case 0: av_log(s->avctx, AV_LOG_ERROR, "Too few bits (%d) left\n", (int)first); break;
    case 1: av_log(s->avctx, AV_LOG_ERROR, "CRC error\n"); break;
    case 2: av_log(s->avctx, AV_LOG_ERROR, "Extra bits CRC error\n"); break;
    case 3: av_log(s->avctx, AV_LOG_ERROR, "sample %d %d too large\n", (int)first, (int)second); break;
    }
    return true;
}

static int wv_decode_status(WavpackFrameContext *s, unsigned dsd, uint64_t bits,
                            uint64_t remaining, uint64_t left, uint64_t right)
{
    uint64_t result;
    return vive_wv_decode_status((uintptr_t)s, dsd, bits, remaining, left, right, AVERROR_INVALIDDATA, &result)
        ? (int)result : AVERROR_INVALIDDATA;
}
