/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>

extern bool vive_srt_header(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern bool vive_srt_packet(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

typedef struct SRTContext {
    unsigned index;
} SRTContext;

static int srt_write_header(AVFormatContext *s)
{
    SRTContext *ctx = s->priv_data;
    enum AVCodecID codec = s->streams[0]->codecpar->codec_id;
    uint64_t ordinal, scale;
    if (!vive_srt_header(codec, AV_CODEC_ID_TEXT, AV_CODEC_ID_SUBRIP, &ordinal, &scale)) {
        av_log(s, AV_LOG_ERROR, "Unsupported subtitles codec: %s\n", avcodec_get_name(codec));
        return AVERROR(EINVAL);
    }
    avpriv_set_pts_info(s->streams[0], 64, 1, scale);
    ctx->index = ordinal;
    return 0;
}

static int srt_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    SRTContext *ctx = s->priv_data;
    size_t size;
    const uint8_t *side = av_packet_get_side_data(pkt, AV_PKT_DATA_SUBTITLE_POSITION, &size);
    /* Two signed timestamps, one ordinal, four signed int coordinates and delimiters. */
    uint8_t header[192];
    uint64_t timing, prefix, next;
    if (!vive_srt_packet(header, sizeof(header), side, size, side != NULL, ctx->index,
                         pkt->pts, pkt->duration, &timing, &prefix, &next))
        return AVERROR_INVALIDDATA;
    if (!prefix) {
        av_log(s, AV_LOG_WARNING, "Insufficient timestamps in event number %d.\n", ctx->index);
    } else {
        /* Direct AVIO callbacks observe each write and can refuse midway. */
        avio_write(s->pb, header, timing);
        if (prefix - timing > 1)
            avio_write(s->pb, header + timing, prefix - timing - 1);
        avio_write(s->pb, header + prefix - 1, 1);
        avio_write(s->pb, pkt->data, pkt->size);
        avio_write(s->pb, header + prefix, 2);
    }
    ctx->index = next;
    return 0;
}
