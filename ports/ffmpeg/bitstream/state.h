/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_BITSTREAM_STATE_H
#define VIVE_FFMPEG_BITSTREAM_STATE_H
#include "libavcodec/get_bits.h"
#include "libavutil/intreadwrite.h"

static inline void vive_ff_load_bits(uint8_t state[24], const GetBitContext *gb)
{
#if CACHED_BITSTREAM_READER
    AV_WL64(state, gb->bits);
    AV_WL32(state + 8, gb->ptr - gb->buffer);
    AV_WL32(state + 12, gb->bits_valid);
#else
    AV_WL32(state + 8, gb->index);
#endif
    AV_WL32(state + 16, gb->size_in_bits);
    state[20] = !!CACHED_BITSTREAM_READER | (!!UNCHECKED_BITSTREAM_READER << 1);
}

static inline void vive_ff_store_bits(GetBitContext *gb, const uint8_t state[24])
{
#if CACHED_BITSTREAM_READER
    gb->bits = AV_RL64(state);
    gb->ptr = gb->buffer + AV_RL32(state + 8);
    gb->bits_valid = AV_RL32(state + 12);
#else
    gb->index = AV_RL32(state + 8);
#endif
}
#endif
