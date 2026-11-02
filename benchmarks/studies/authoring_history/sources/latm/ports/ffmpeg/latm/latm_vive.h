/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_latm.h"

static int latm_decode_extradata(AVFormatContext *s, const uint8_t *data, size_t size)
{
    LATMContext *ctx = s->priv_data;
    uint64_t reason, detail, object, channels, offset;
    if (!vive_latm_config(data, size, ctx->object_type, &reason, &detail, &object, &channels, &offset))
        return AVERROR_INVALIDDATA;
    if (reason != 4)
        ctx->off = reason && reason < 4 ? AVERROR_INVALIDDATA : (int)offset;
    if (reason) {
        switch (reason) {
        case 2: av_log(s, AV_LOG_ERROR, "Invalid chan_config %u\n", (unsigned)detail); break;
        case 3: av_log(s, AV_LOG_ERROR, "Invalid sample rate %d\n", (int)detail); break;
        case 4: av_log(s, AV_LOG_ERROR, "Extradata is larger than currently supported.\n"); break;
        case 5: av_log(s, AV_LOG_ERROR, "BUG: ALS offset is not byte-aligned\n"); break;
        case 6: av_log(s, AV_LOG_ERROR, "Muxing MPEG-4 AOT %u in LATM is not supported\n", (unsigned)detail); break;
        }
        return AVERROR_INVALIDDATA;
    }
    ctx->channel_conf = channels;
    ctx->object_type = object;
    return 0;
}

static int latm_write_header(AVFormatContext *s)
{
    AVCodecParameters *par = s->streams[0]->codecpar;
    if (par->codec_id == AV_CODEC_ID_AAC_LATM)
        return 0;
    if (par->codec_id != AV_CODEC_ID_AAC && par->codec_id != AV_CODEC_ID_MP4ALS) {
        av_log(s, AV_LOG_ERROR, "Only AAC, LATM and ALS are supported\n");
        return AVERROR(EINVAL);
    }
    return par->extradata_size > 0 ? latm_decode_extradata(s, par->extradata, par->extradata_size) : 0;
}

static int latm_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    LATMContext *ctx = s->priv_data;
    AVCodecParameters *par = s->streams[0]->codecpar;
    uint8_t header[3];
    uint64_t action, reason, length, next;
    if (!vive_latm_input(pkt->data, pkt->size, par->codec_id == AV_CODEC_ID_AAC_LATM, !!par->extradata, &action))
        return AVERROR_INVALIDDATA;
    if (!action)
        return ff_raw_write_packet(s, pkt);
    if (action == 1) {
        size_t size;
        const uint8_t *config = av_packet_get_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, &size);
        if (!size || latm_decode_extradata(s, config, size) < 0)
            return AVERROR_INVALIDDATA;
        int ret = ff_alloc_extradata(par, size);
        if (ret < 0)
            return ret;
        memcpy(par->extradata, config, size);
    }
    if (!vive_latm_frame(pkt->data, pkt->size, par->extradata, par->extradata_size,
                         header, sizeof(header), ctx->buffer, sizeof(ctx->buffer), ctx->object_type,
                         ctx->channel_conf, ctx->off, ctx->counter, ctx->mod, &reason, &length, &next))
        return AVERROR_INVALIDDATA;
    ctx->counter = next;
    if (reason) {
        av_log(s, AV_LOG_ERROR, "LATM packet size larger than maximum size 0x1fff\n");
        return AVERROR_INVALIDDATA;
    }
    avio_write(s->pb, header, sizeof(header));
    avio_write(s->pb, ctx->buffer, length);
    return 0;
}

static int latm_check_bitstream(AVFormatContext *s, AVStream *st, const AVPacket *pkt)
{
    uint64_t needed;
    if (!vive_latm_filter(pkt->data, pkt->size, st->codecpar->codec_id == AV_CODEC_ID_AAC, &needed))
        return AVERROR_INVALIDDATA;
    return needed ? ff_stream_add_bitstream_filter(st, "aac_adtstoasc", NULL) : 1;
}
