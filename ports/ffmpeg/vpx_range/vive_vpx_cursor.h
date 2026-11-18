/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VPX_CURSOR_H
#define VIVE_FFMPEG_VPX_CURSOR_H
#include "libavcodec/vpx_rac.h"
#include "libavutil/intreadwrite.h"

/* The last two-byte refill may straddle the logical end by one byte.
 * FFmpeg's input padding supplies that byte even at the end of a packet. */
static inline size_t vive_vpx_load_cursor(uint8_t state[32], const VPXRangeCoder *c)
{
    AV_WL64(state, 0);
    AV_WL64(state + 8, c->high);
    AV_WL64(state + 16, (int64_t)c->bits);
    AV_WL64(state + 24, c->code_word);
    return c->buffer < c->end ? c->end - c->buffer + 1 : 0;
}

static inline void vive_vpx_store_cursor(VPXRangeCoder *c, const uint8_t state[32])
{
    c->buffer += AV_RL64(state);
    c->high = AV_RL64(state + 8);
    c->bits = AV_RL64(state + 16);
    c->code_word = AV_RL64(state + 24);
}
#endif
