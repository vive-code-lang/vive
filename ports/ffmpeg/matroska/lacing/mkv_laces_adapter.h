/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_laces.h"

static int matroska_parse_laces(MatroskaDemuxContext *matroska, uint8_t **buf,
                                int size, int type, AVIOContext *pb,
                                uint32_t lace_size[256], int *laces)
{
    uint64_t count, consumed, error, detail;
    int64_t pos;
    if (!vive_mkv_block_sizes(*buf, size, type, HAVE_BIGENDIAN, (uint8_t *)lace_size,
                              256 * sizeof(*lace_size), &count, &consumed, &error, &detail))
        return AVERROR_BUG;
    *laces = count;
    switch (error) {
    case 0:
        *buf += consumed;
        return 0;
    case 2:
        pos = avio_tell(pb) + 3 + detail;
        av_log(matroska->ctx, AV_LOG_ERROR,
               "0x00 at pos %"PRId64" (0x%"PRIx64") invalid as first byte of an EBML number\n",
               pos, pos);
        break;
    case 3:
        pos = avio_tell(pb) + 3 + detail;
        av_log(matroska->ctx, AV_LOG_ERROR, "File ended prematurely at pos. %"PRIu64" (0x%"PRIx64")\n",
               (uint64_t)pos, (uint64_t)pos);
        return AVERROR(EIO);
    }
    return AVERROR_INVALIDDATA;
}
