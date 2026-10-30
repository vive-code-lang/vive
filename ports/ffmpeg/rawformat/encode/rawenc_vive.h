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

bool vive_rawenc_avio_seek(uint64_t io, uint64_t at)
{
    avio_seek((AVIOContext *)(uintptr_t)io, (int64_t)at, SEEK_SET);
    return true;
}

bool vive_rawenc_avio_wb32(uint64_t io, uint64_t value)
{
    avio_wb32((AVIOContext *)(uintptr_t)io, value);
    return true;
}

#if CONFIG_ADX_MUXER
static int adx_write_trailer(AVFormatContext *s)
{
    int seekable = s->pb->seekable & AVIO_SEEKABLE_NORMAL;
    int64_t size = seekable ? avio_tell(s->pb) : 0;
    uint64_t patched;
    return vive_rawenc_adx_trailer((uintptr_t)s->pb, seekable, size,
            s->streams[0]->codecpar->ch_layout.nb_channels, &patched) ? 0 : AVERROR_INVALIDDATA;
}
#endif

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

#if CONFIG_H264_MUXER || CONFIG_HEVC_MUXER || CONFIG_VVC_MUXER || CONFIG_OBU_MUXER
static int rawenc_bitstream(AVStream *st, const AVPacket *pkt, bool always, const char *filter, const char *opts)
{
    uint64_t install;
    if (!vive_rawenc_filter(pkt->data, pkt->size, always, &install))
        return AVERROR_INVALIDDATA;
    return install ? ff_stream_add_bitstream_filter(st, filter, opts) : 1;
}
#endif
