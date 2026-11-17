/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_id3.h>
#include "libavutil/avassert.h"

int ff_id3v2_match(const uint8_t *buf, const char *magic)
{
    uint64_t match;
    av_assert0(vive_id3_header_match(buf, ID3v2_HEADER_SIZE, 0, magic[0], magic[1], magic[2], &match));
    return match;
}

int ff_id3v2_tag_len(const uint8_t *buf)
{
    uint64_t size;
    av_assert0(vive_id3_header_length(buf, ID3v2_HEADER_SIZE, 0, &size));
    return size;
}
