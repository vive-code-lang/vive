/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AAC_SBR_BITS_H
#define FF_VIVE_AAC_SBR_BITS_H
#include "libavcodec/avcodec.h"
#include "libavcodec/get_bits.h"

#define SBR_PACKET(gb) (gb)->buffer, (get_bits_bytesize(gb, 1) + (size_t)AV_INPUT_BUFFER_PADDING_SIZE)
static inline uint64_t sbr_cursor_limit(const GetBitContext *gb)
{
    return UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)gb->size_in_bits_plus8;
}
#endif
