/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavcodec/packet.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"

static void messages(void *ptr, int level, const char *format, va_list ap)
{
    if (level <= AV_LOG_WARNING) vfprintf(stderr, format, ap);
}

static int start(AVFormatContext **out, const char *url, enum AVCodecID id)
{
    int ret = avformat_alloc_output_context2(out, NULL, "srt", url);
    if (ret < 0) return ret;
    AVFormatContext *s = *out;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return AVERROR(ENOMEM);
    st->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    st->codecpar->codec_id = id;
    st->time_base = (AVRational){1, 17};
    s->avoid_negative_ts = AVFMT_AVOID_NEG_TS_DISABLED;
    ret = avio_open(&s->pb, url, AVIO_FLAG_WRITE);
    if (ret >= 0) ret = avformat_write_header(s, NULL);
    fprintf(stderr, "header=%d timebase=%d/%d wrap=%d\n",
            ret, st->time_base.num, st->time_base.den, st->pts_wrap_bits);
    return ret;
}

static void finish(AVFormatContext *s, int header)
{
    if (!s) return;
    if (header >= 0) fprintf(stderr, "trailer=%d\n", av_write_trailer(s));
    if (s->pb) fprintf(stderr, "close=%d\n", avio_closep(&s->pb));
    avformat_free_context(s);
}

static int packet(AVFormatContext *s, const char *route, int64_t pts, int64_t duration,
                  const uint8_t *body, int n, int side_size)
{
    AVPacket *p = av_packet_alloc();
    int ret = p ? av_new_packet(p, n) : AVERROR(ENOMEM);
    if (ret < 0) goto done;
    memcpy(p->data, body, n);
    if (side_size >= 0) {
        uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_SUBTITLE_POSITION, side_size);
        if (!side) { ret = AVERROR(ENOMEM); goto done; }
        memset(side, 0xa5, side_size);
        if (side_size == 16) {
            AV_WL32(side, 7); AV_WL32(side + 4, -41);
            AV_WL32(side + 8, INT32_MAX); AV_WL32(side + 12, INT32_MIN);
        }
    }
    p->pts = p->dts = pts;
    p->duration = duration;
    if (!strcmp(route, "callback")) {
        ret = ffofmt(s->oformat)->write_packet(s, p);
    } else if (!strcmp(route, "interleaved")) {
        ret = av_interleaved_write_frame(s, p);
        if (p->buf || p->data || p->side_data_elems) abort();
    } else {
        ret = av_write_frame(s, p);
        if (p->size != n || (n && memcmp(p->data, body, n)) || p->side_data_elems != (side_size >= 0)) abort();
    }
done:
    fprintf(stderr, "packet=%d\n", ret);
    av_packet_free(&p);
    return ret;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    av_log_set_callback(messages);
    const char *route = argv[1];
    enum AVCodecID id = !strcmp(argv[2], "text") ? AV_CODEC_ID_TEXT :
                        !strcmp(argv[2], "subrip") ? AV_CODEC_ID_SUBRIP : AV_CODEC_ID_ASS;
    AVFormatContext *s = NULL, *aux = NULL;
    int h = start(&s, argv[3], id);
    if (h < 0) { finish(s, h); return id != AV_CODEC_ID_ASS; }
    int other = start(&aux, argv[4], id);
    if (other < 0) { finish(s, h); finish(aux, other); return 1; }
    static const uint8_t opaque[] = { '<','i','>','A','\n','B','<','/','i','>',0,0xff,'\r','\n' };
    static const uint8_t text[] = "next";
    packet(s, route, -3661001, 1001, opaque, sizeof(opaque), 16);
    packet(aux, route, AV_NOPTS_VALUE, 1, (const uint8_t *)"unset", 5, -1);
    packet(aux, route, 7501, 43, text, sizeof(text) - 1, -1);
    packet(s, route, -18, 20, text, sizeof(text) - 1, 4);
    packet(s, route, 0, 0, text, 0, 0);
    packet(s, route, 2345, -1, text, sizeof(text) - 1, -1);
    packet(s, route, 3000, 21, text, sizeof(text) - 1, 15);
    if (!strcmp(route, "callback"))
        packet(s, route, AV_NOPTS_VALUE, 1, text, sizeof(text) - 1, -1);
    packet(aux, route, 22001, 25, opaque, sizeof(opaque), 16);
    packet(s, route, 360000000, 1234, text, sizeof(text) - 1, -1);
    packet(s, route, INT64_C(2147483648) * 1000, 67123, text, sizeof(text) - 1, -1);
    packet(s, route, INT64_MAX - 1234, 1234, text, sizeof(text) - 1, -1);
    finish(s, h); finish(aux, other);
    return 0;
}
