/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ivf_vive.h"
#include "libavutil/avassert.h"

static int ivf_init(AVFormatContext *s)
{
    AVStream *st = s->streams[0];
    uint64_t mode;
    int ret = 0;
    if (!vive_ivf_mux_mode(av_codec_get_tag(s->oformat->codec_tag, st->codecpar->codec_id), &mode)) {
        av_log(s, AV_LOG_ERROR, "Currently only VP8, VP9 and AV1 are supported!\n");
        return AVERROR(EINVAL);
    }
    if (mode == 1)
        ret = ff_stream_add_bitstream_filter(st, "vp9_superframe", NULL);
    else if (mode == 2)
        ret = ff_stream_add_bitstream_filter(st, "av1_metadata", "td=insert");
    return ret < 0 ? ret : 0;
}

static int ivf_write_header(AVFormatContext *s)
{
    const AVStream *st = s->streams[0];
    const AVCodecParameters *par = st->codecpar;
    uint8_t header[32];
    uint64_t written;
    av_assert0(vive_ivf_write_header(header, sizeof(header),
                 av_codec_get_tag(s->oformat->codec_tag, par->codec_id), par->width, par->height,
                 (unsigned)st->time_base.den, (unsigned)st->time_base.num, &written));
    avio_write(s->pb, header, 4);
    for (unsigned i = 4; i < written; i++)
        avio_w8(s->pb, header[i]);
    return 0;
}

static int ivf_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    IVFEncContext *ctx = s->priv_data;
    uint8_t header[12];
    uint64_t next;
    av_assert0(vive_ivf_write_packet(header, sizeof(header), pkt->size, pkt->pts,
                                    ctx->frame_cnt, &next));
    for (int i = 0; i < sizeof(header); i++)
        avio_w8(s->pb, header[i]);
    avio_write(s->pb, pkt->data, pkt->size);
    ctx->frame_cnt = next;
    ctx->last_pkt_duration = pkt->duration;
    ctx->last_pts = pkt->pts;
    return 0;
}

static int ivf_write_trailer(AVFormatContext *s)
{
    IVFEncContext *ctx = s->priv_data;
    uint8_t patch[4];
    uint64_t written;
    av_assert0(vive_ivf_trailer(patch, sizeof(patch), s->pb->seekable & AVIO_SEEKABLE_NORMAL,
                               ctx->frame_cnt, &written));
    if (written) {
        int64_t end = avio_tell(s->pb);
        avio_seek(s->pb, 24, SEEK_SET);
        for (unsigned i = 0; i < written; i++)
            avio_w8(s->pb, patch[i]);
        avio_seek(s->pb, end, SEEK_SET);
    }
    return 0;
}
