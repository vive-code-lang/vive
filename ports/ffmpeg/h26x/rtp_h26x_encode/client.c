/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/rtpenc.h"
#include "libavutil/bprint.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#ifdef RTP_H26X_ENCODER_FIXTURES
#include "encode.h"
#endif

static AVBPrint *diagnostics;

static void capture_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (diagnostics && (!strncmp(fmt, "Sending NAL ", 12) || !strncmp(fmt, "NAL size ", 9) ||
                        !strncmp(fmt, "rtp_send_data size=", 19) || !strncmp(fmt, "RTP/H.261 packet", 16) ||
                        !strncmp(fmt, "Unable to split H.263", 21)))
        av_vbprintf(diagnostics, fmt, args);
}

static int datagram(void *opaque, const uint8_t *data, int size)
{
    uint8_t head[4];
    AVBPrint *out = opaque;
    AV_WB32(head, size);
    av_bprint_append_data(out, (const char *)head, sizeof(head));
    av_bprint_append_data(out, (const char *)data, size);
    return size;
}

int main(int argc, char **argv)
{
    uint8_t header[8];
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(capture_log);
#ifdef RTP_H26X_ENCODER_FIXTURES
    if (argc == 2)
        return encode_sample(!strcmp(argv[1], "h261") ? AV_CODEC_ID_H261 : AV_CODEC_ID_H263);
#endif
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        int capacity = AV_RB16(header), flags = header[2], hevc = flags & 1, width = header[3];
        unsigned packets = AV_RB16(header + 4), initial_seq = AV_RB16(header + 6);
        AVFormatContext *f;
        if (avformat_alloc_output_context2(&f, NULL, "rtp", NULL) < 0)
            return 1;
        AVBPrint wire, log;
        av_bprint_init(&wire, 0, AV_BPRINT_SIZE_UNLIMITED);
        av_bprint_init(&log, 0, AV_BPRINT_SIZE_UNLIMITED);
        AVIOContext *pb = avio_alloc_context(av_malloc(capacity + 64), capacity + 64, 1, &wire, NULL, datagram, NULL);
        if (!pb)
            return 1;
        f->pb = pb;
        f->packet_size = pb->max_packet_size = capacity + 12;
        f->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_BITEXACT;
        AVStream *st = avformat_new_stream(f, NULL);
        if (!st)
            return 1;
        if (flags & 8) {
            st->codecpar->codec_id = AV_CODEC_ID_H261;
            f->strict_std_compliance = FF_COMPLIANCE_EXPERIMENTAL;
        } else if (flags & 16) {
            st->codecpar->codec_id = flags & 32 ? AV_CODEC_ID_H263P : AV_CODEC_ID_H263;
        } else {
            st->codecpar->codec_id = hevc ? AV_CODEC_ID_HEVC : AV_CODEC_ID_H264;
        }
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->width = st->codecpar->height = 64;
        st->time_base = (AVRational){ 1, 90000 };
        if (width) {
            int n = hevc ? 22 : 5;
            st->codecpar->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
            st->codecpar->extradata_size = n;
            st->codecpar->extradata[0] = 1;
            st->codecpar->extradata[n - 1] = width - 1;
        }
        RTPMuxContext *s = f->priv_data;
        s->flags = FF_RTP_FLAG_SKIP_RTCP | (flags & 2 ? FF_RTP_FLAG_H264_MODE0 : 0);
        if (flags & 64)
            s->flags |= FF_RTP_FLAG_RFC2190;
        s->seq = initial_seq;
        s->ssrc = 0x1234abcd;
        s->payload_type = 105;
        if (avformat_write_header(f, NULL) < 0)
            return 1;
        s->base_timestamp = 0xfffffff2;
        s->octet_count = 0xfffffff0;
        s->packet_count = 0xfffffffe;
        diagnostics = &log;
        int ret = 0;
        for (unsigned i = 0; i < packets; i++) {
            uint8_t length[4];
            if (fread(length, 1, sizeof(length), stdin) != sizeof(length))
                return 1;
            unsigned size = AV_RB32(length);
            AVPacket *pkt = av_packet_alloc();
            if (av_new_packet(pkt, size) < 0 || fread(pkt->data, 1, size, stdin) != size)
                return 1;
            if (flags & 16) {
                if (fread(length, 1, sizeof(length), stdin) != sizeof(length))
                    return 1;
                unsigned side = AV_RB32(length);
                if (side && fread(av_packet_new_side_data(pkt, AV_PKT_DATA_H263_MB_INFO, side),
                                   1, side, stdin) != side)
                    return 1;
            }
            pkt->pts = pkt->dts = 10 + 7 * i;
            if (flags & 4) {
                s->cur_timestamp = s->base_timestamp + pkt->pts;
                ff_rtp_send_h264_hevc(f, pkt->data, size);
            } else {
                ret = av_write_frame(f, pkt);
            }
            av_packet_free(&pkt);
            if (ret < 0)
                return 1;
        }
        diagnostics = NULL;
        uint8_t state[32];
        AV_WB32(state, s->seq);
        AV_WB32(state + 4, s->timestamp);
        AV_WB32(state + 8, s->octet_count);
        AV_WB32(state + 12, s->packet_count);
        AV_WB32(state + 16, s->buf_ptr - s->buf);
        AV_WB32(state + 20, s->buffered_nals);
        AV_WB32(state + 24, wire.len);
        AV_WB32(state + 28, log.len);
        if (!av_bprint_is_complete(&wire) || !av_bprint_is_complete(&log) ||
            fwrite(state, 1, sizeof(state), stdout) != sizeof(state) ||
            fwrite(wire.str, 1, wire.len, stdout) != wire.len ||
            fwrite(log.str, 1, log.len, stdout) != log.len)
            return 1;
        av_write_trailer(f);
        av_freep(&pb->buffer);
        avio_context_free(&pb);
        avformat_free_context(f);
        av_bprint_finalize(&wire, NULL);
        av_bprint_finalize(&log, NULL);
    }
    return ferror(stdin);
}
