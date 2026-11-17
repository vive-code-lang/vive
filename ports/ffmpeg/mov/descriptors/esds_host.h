/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "context.h"
int ff_mov_read_esds(AVFormatContext *format, AVIOContext *pb)
{
    Mp4DescriptorIO io = { format, pb, NULL };
    uint64_t status;
    return vive_mp4_desc_esds((uintptr_t)&io, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}
