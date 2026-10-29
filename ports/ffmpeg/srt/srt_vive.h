/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <srt_calls.h>

typedef struct {
    unsigned index;
} SRTContext;

typedef struct {
    AVFormatContext *format;
    AVPacket *packet;
    uint8_t header[192];
} SRTEvent;

bool ff_vive_srt_scale(uint64_t ctx, uint64_t denominator)
{
    AVFormatContext *s = (void *)(uintptr_t)ctx;
    avpriv_set_pts_info(s->streams[0], 64, 1, denominator);
    return true;
}

bool ff_vive_srt_invalid_codec(uint64_t ctx, uint64_t codec)
{
    AVFormatContext *s = (void *)(uintptr_t)ctx;
    av_log(s, AV_LOG_ERROR, "Unsupported subtitles codec: %s\n", avcodec_get_name(codec));
    return true;
}

bool ff_vive_srt_warn_time(uint64_t ctx, uint64_t ordinal)
{
    AVFormatContext *s = (void *)(uintptr_t)ctx;
    av_log(s, AV_LOG_WARNING, "Insufficient timestamps in event number %d.\n", (int)ordinal);
    return true;
}

bool ff_vive_srt_write_piece(uint64_t event, uint64_t start, uint64_t size)
{
    SRTEvent *e = (void *)(uintptr_t)event;
    avio_write(e->format->pb, e->header + start, size);
    return true;
}

bool ff_vive_srt_write_data(uint64_t event)
{
    SRTEvent *e = (void *)(uintptr_t)event;
    avio_write(e->format->pb, e->packet->data, e->packet->size);
    return true;
}

bool ff_vive_srt_live_index(uint64_t ctx, uint64_t *ordinal)
{
    AVFormatContext *s = (void *)(uintptr_t)ctx;
    SRTContext *state = s->priv_data;
    *ordinal = state->index;
    return true;
}

bool ff_vive_srt_publish_index(uint64_t ctx, uint64_t ordinal)
{
    AVFormatContext *s = (void *)(uintptr_t)ctx;
    SRTContext *state = s->priv_data;
    state->index = ordinal;
    return true;
}

static int srt_write_header(AVFormatContext *s)
{
    enum AVCodecID codec = s->streams[0]->codecpar->codec_id;
    return vive_srt_header((uintptr_t)s, codec, AV_CODEC_ID_TEXT, AV_CODEC_ID_SUBRIP) ? 0 : AVERROR(EINVAL);
}

static int srt_write_packet(AVFormatContext *s, AVPacket *packet)
{
    SRTContext *state = s->priv_data;
    SRTEvent e;
    size_t n;
    const uint8_t *side = av_packet_get_side_data(packet, AV_PKT_DATA_SUBTITLE_POSITION, &n);
    e.format = s;
    e.packet = packet;
    return vive_srt_packet((uintptr_t)&e, (uintptr_t)s, e.header, sizeof(e.header), side, n, side != NULL,
                           state->index, packet->pts, packet->duration) ? 0 : AVERROR_INVALIDDATA;
}
