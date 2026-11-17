/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_H26X_BIT_CONTEXT_H
#define VIVE_FFMPEG_H26X_BIT_CONTEXT_H
#include <stddef.h>
#include <stdint.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/get_bits.h"

/* The byte view retains FFmpeg's readable padding. end is the declared bit
 * length; limit is the cursor bound chosen by this translation unit. */
typedef struct FFViveH26xBits {
    const uint8_t *data;
    size_t bytes;
    uint64_t pos, end, limit;
} FFViveH26xBits;

static inline FFViveH26xBits ff_vive_h26x_bits(GetBitContext *gb)
{
    uint64_t pos = get_bits_count(gb);
    uint64_t end = pos + get_bits_left(gb);
    return (FFViveH26xBits){ gb->buffer, get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE,
                             pos, end, UNCHECKED_BITSTREAM_READER ? UINT64_MAX : end + 8 };
}

static inline void ff_vive_h26x_at(GetBitContext *gb, uint64_t pos)
{
    skip_bits_long(gb, (int)pos - get_bits_count(gb));
}
#endif
