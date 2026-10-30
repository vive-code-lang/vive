/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rawenc.h"

/* A stack-bound association lends the same byte extent admitted by Vive.
   The callback cannot outlive ff_raw_write_packet. */
struct ViveRawWrite { AVIOContext *pb; const uint8_t *bytes; };

bool vive_rawenc_avio_write(uint64_t io, uint64_t offset, uint64_t count)
{
    struct ViveRawWrite *w = (void *)(uintptr_t)io;
    const uint8_t *src = w->bytes;
    if (offset) src += offset;
    avio_write(w->pb, src, count);
    return true;
}

int ff_raw_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    struct ViveRawWrite io = {s->pb, pkt->data};
    uint64_t written;
    return vive_rawenc_packet(pkt->data, pkt->size, (uintptr_t)&io, &written) ? 0 : AVERROR_INVALIDDATA;
}

#if CONFIG_DATA_MUXER
static av_cold int force_one_stream(AVFormatContext *s)
{
    uint64_t accepted;
    if (!vive_rawenc_data_streams(s->nb_streams, &accepted) || !accepted) {
        av_log(s, VIVE_RAW_DATA_LEVEL, "%s", VIVE_RAW_DATA_MESSAGE);
        return VIVE_RAW_DATA_ERROR;
    }
    return 0;
}
#endif
