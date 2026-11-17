/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ivf_vive.h"

bool ff_vive_ivf_codec_error(uint64_t format)
{
    av_log((void *)(uintptr_t)format, AV_LOG_ERROR, "Currently only VP8, VP9 and AV1 are supported!\n");
    return true;
}

bool ff_vive_ivf_superframe(uint64_t stream, uint64_t *result)
{
    *result = ff_stream_add_bitstream_filter((AVStream *)(uintptr_t)stream, "vp9_superframe", NULL);
    return true;
}

bool ff_vive_ivf_delimiter(uint64_t stream, uint64_t *result)
{
    *result = ff_stream_add_bitstream_filter((AVStream *)(uintptr_t)stream, "av1_metadata", "td=insert");
    return true;
}

bool ff_vive_ivf_w8(uint64_t io, uint64_t value)
{
    avio_w8((AVIOContext *)(uintptr_t)io, value);
    return true;
}

bool ff_vive_ivf_write(uint64_t io, const uint8_t *data, size_t size)
{
    avio_write((AVIOContext *)(uintptr_t)io, data, size);
    return true;
}

bool ff_vive_ivf_tell(uint64_t io, uint64_t *pos)
{
    *pos = avio_tell((AVIOContext *)(uintptr_t)io);
    return true;
}

bool ff_vive_ivf_seek(uint64_t io, uint64_t pos)
{
    avio_seek((AVIOContext *)(uintptr_t)io, (int64_t)pos, SEEK_SET);
    return true;
}

bool ff_vive_ivf_record(uint64_t state, uint64_t next, uint64_t pts, uint64_t duration)
{
    IVFEncContext *ctx = (IVFEncContext *)(uintptr_t)state;
    ctx->frame_cnt = (unsigned)next;
    ctx->last_pts = pts;
    ctx->last_pkt_duration = duration;
    return true;
}

static int ivf_init(AVFormatContext *s)
{
    AVStream *st = s->streams[0];
    uint64_t status;
    return vive_ivf_output_init((uintptr_t)s, (uintptr_t)st,
                                av_codec_get_tag(s->oformat->codec_tag, st->codecpar->codec_id),
                                AVERROR(EINVAL), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int ivf_write_header(AVFormatContext *s)
{
    const AVStream *st = s->streams[0];
    const AVCodecParameters *par = st->codecpar;
    uint8_t wire[32];
    return vive_ivf_output_header((uintptr_t)s->pb, wire, sizeof(wire),
                                  av_codec_get_tag(s->oformat->codec_tag, par->codec_id),
                                  par->width, par->height,
                                  (unsigned)st->time_base.den, (unsigned)st->time_base.num)
           ? 0 : AVERROR_BUG;
}

static int ivf_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    IVFEncContext *ctx = s->priv_data;
    uint8_t wire[12];
    return vive_ivf_output_packet((uintptr_t)s->pb, (uintptr_t)ctx, wire, sizeof(wire),
                                  pkt->data, pkt->size, pkt->pts, pkt->duration, ctx->frame_cnt)
           ? 0 : AVERROR_BUG;
}

static int ivf_write_trailer(AVFormatContext *s)
{
    const IVFEncContext *ctx = s->priv_data;
    uint8_t wire[4];
    return vive_ivf_output_trailer((uintptr_t)s->pb, wire, sizeof(wire),
                                   s->pb->seekable & AVIO_SEEKABLE_NORMAL, ctx->frame_cnt)
           ? 0 : AVERROR_BUG;
}
