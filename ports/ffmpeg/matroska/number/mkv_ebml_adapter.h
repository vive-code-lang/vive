/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_ebml.h"

bool ff_vive_mkv_octet(uint64_t io, uint64_t *byte, uint64_t *eof)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    *byte = avio_r8(pb);
    *eof = pb->eof_reached;
    return true;
}

bool ff_vive_mkv_io_status(uint64_t io, uint64_t *pos, uint64_t *error)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    *pos = avio_tell(pb);
    *error = pb->error;
    return true;
}

bool ff_vive_mkv_vint_log(uint64_t context, uint64_t event, uint64_t pos, uint64_t byte,
                          uint64_t width, uint64_t maximum)
{
    void *ctx = (void *)(uintptr_t)context;
    switch (event) {
    case 0:
        av_log(ctx, AV_LOG_ERROR, "0x00 at pos %"PRId64" (0x%"PRIx64") invalid as first byte "
               "of an EBML number\n", (int64_t)pos, pos);
        break;
    case 1:
        av_log(ctx, AV_LOG_ERROR, "Length %d indicated by an EBML number's first byte 0x%02x "
               "at pos %"PRId64" (0x%"PRIx64") exceeds max length %d.\n",
               (int)width, (unsigned)byte, (int64_t)pos, pos, (int)maximum);
        break;
    case 2:
        av_log(ctx, AV_LOG_ERROR, "Read error at pos. %"PRIu64" (0x%"PRIx64")\n", pos, pos);
        break;
    case 3:
        av_log(ctx, AV_LOG_ERROR, "File ended prematurely at pos. %"PRIu64" (0x%"PRIx64")\n", pos, pos);
        break;
    }
    return true;
}

static int ebml_read_num(MatroskaDemuxContext *matroska, AVIOContext *pb,
                         int max_size, uint64_t *number, int eof_forbidden)
{
    uint64_t status, value;
    if (!vive_mkv_read_number((uintptr_t)matroska->ctx, (uintptr_t)pb, max_size, eof_forbidden,
                              AVERROR_INVALIDDATA, AVERROR(EIO), AVERROR_EOF, &status, &value))
        return AVERROR_BUG;
    if ((int64_t)status > 0)
        *number = value;
    return (int)(int64_t)status;
}
