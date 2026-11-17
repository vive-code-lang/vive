/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include "libavcodec/defs.h"
#include "libavformat/avformat.h"
#include "libavformat/rtpdec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct Session {
    AVFormatContext *format;
    AVStream *stream;
    const RTPDynamicProtocolHandler *handler;
    PayloadContext *payload;
    RTPDemuxContext *rtp;
} Session;

static int session_init(Session *s, const RTPDynamicProtocolHandler *h, unsigned queue, int payload_type)
{
    s->handler = h;
    s->format = avformat_alloc_context();
    s->payload = av_mallocz(h->priv_data_size);
    if (!s->format || !s->payload || !avformat_new_stream(s->format, NULL))
        return -1;
    s->stream = avformat_new_stream(s->format, NULL);
    if (!s->stream)
        return -1;
    s->stream->codecpar->codec_type = h->codec_type;
    s->stream->codecpar->codec_id = h->codec_id;
    s->stream->time_base = (AVRational){ 1, 90000 };
    s->rtp = ff_rtp_parse_open(s->format, s->stream, payload_type, queue);
    if (!s->rtp)
        return -1;
    ff_rtp_parse_set_dynamic_protocol(s->rtp, s->payload, h);
    return 0;
}

static void session_close(Session *s)
{
    if (s->rtp)
        ff_rtp_parse_close(s->rtp);
    if (s->handler && s->handler->close && s->payload)
        s->handler->close(s->payload);
    av_freep(&s->payload);
    avformat_free_context(s->format);
    *s = (Session){ 0 };
}

static int report(Session *s, const AVPacket *pkt, int status, uint32_t timestamp)
{
    uint8_t out[48];
    const AVCodecParameters *par = s->stream->codecpar;
    AV_WB32(out, status);
    AV_WB32(out + 4, pkt->stream_index);
    AV_WB32(out + 8, pkt->flags);
    AV_WB32(out + 12, timestamp);
    AV_WB64(out + 16, pkt->pts);
    AV_WB64(out + 24, pkt->dts);
    AV_WB32(out + 32, par->width);
    AV_WB32(out + 36, par->height);
    AV_WB32(out + 40, par->extradata_size);
    AV_WB32(out + 44, pkt->size);
    return fwrite(out, 1, sizeof(out), stdout) == sizeof(out) &&
           (!par->extradata_size || fwrite(par->extradata, 1, par->extradata_size, stdout) == par->extradata_size) &&
           (!pkt->size || fwrite(pkt->data, 1, pkt->size, stdout) == pkt->size);
}

int main(void)
{
    const RTPDynamicProtocolHandler *h = ff_rtp_handler_find_by_name("H265", AVMEDIA_TYPE_VIDEO);
    Session s = { 0 };
    uint8_t head[12];
    AVPacket *pkt = av_packet_alloc();
    if (!h || h->codec_id != AV_CODEC_ID_HEVC || !pkt)
        return 1;
    av_log_set_level(AV_LOG_TRACE);
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        int size = AV_RB32(head), op = head[4], flags = head[5], ret;
        unsigned seq = AV_RB16(head + 6);
        uint32_t timestamp = AV_RB32(head + 8);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 1;
        av_packet_unref(pkt);
        pkt->stream_index = 37;
        if (flags & 128) {
            av_max_alloc(seq ? seq : 1);
            flags &= 127;
        }
        if (op == 0) {
            session_close(&s);
            if (size && data[0] == '#')
                h = ff_rtp_handler_find_by_id(atoi((const char *)data + 1), AVMEDIA_TYPE_VIDEO);
            else if (size)
                h = ff_rtp_handler_find_by_name((const char *)data, AVMEDIA_TYPE_VIDEO);
            if (!h)
                return 1;
            ret = session_init(&s, h, flags, seq ? seq : 96);
            if (ret < 0)
                return 1;
        } else if (op == 1) {
            ret = h->parse_sdp_a_line(s.format, flags ? -1 : s.stream->index, s.payload, (const char *)data);
        } else if (op == 2) {
            ret = h->parse_packet(s.format, s.payload, s.stream, pkt, &timestamp, data, size, seq, flags);
        } else if (op == 3) {
            ret = ff_rtp_parse_packet(s.rtp, pkt, &data, size);
        } else {
            ret = ff_rtp_parse_packet(s.rtp, pkt, NULL, 0);
        }
        av_max_alloc(INT_MAX);
        if (!report(&s, pkt, ret, timestamp))
            return 1;
        av_free(data);
    }
    session_close(&s);
    av_packet_free(&pkt);
    return ferror(stdin) || ferror(stdout);
}
