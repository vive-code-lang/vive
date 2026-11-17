/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/av1_parse.h"
#include "libavformat/avformat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void parse(AV1Packet *obus, AVCodecParserContext *p, AVCodecContext *c, const uint8_t *data, int n, int64_t pts)
{
    int split = ff_av1_packet_split(obus, data, n, c);
    printf("split %d %d %d", split, obus->nb_obus, obus->obus_allocated);
    for (int i = 0; i < obus->nb_obus; ++i) {
        const AV1OBU *u = &obus->obus[i];
        printf(" %d,%d,%d,%d,%d,%td,%d", u->type, u->temporal_id, u->spatial_id, u->size_bits,
               u->size, u->raw_data-data, u->raw_size);
    }
    putchar('\n');
    uint8_t *out = NULL;
    int out_size = 0;
    int consumed = av_parser_parse2(p, c, &out, &out_size, data, n, pts, pts, pts);
    printf("packet %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d/%d %d/%d\n",
           n, consumed, out_size, out == data, p->width, p->height, p->format, p->key_frame,
           p->pict_type, p->picture_structure, p->coded_width, p->coded_height, c->profile, c->level,
           c->color_primaries, c->color_trc, c->colorspace, c->color_range,
           c->framerate.num, c->framerate.den, c->sample_aspect_ratio.num, c->sample_aspect_ratio.den);
}

static int trace(const char *path, int corrupt)
{
    AV1Packet obus = {0};
    AVFormatContext *fmt = NULL;
    AVCodecParserContext *p = av_parser_init(AV_CODEC_ID_AV1);
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    AVPacket *pkt = av_packet_alloc();
    uint8_t delimiter[2 + AV_INPUT_BUFFER_PADDING_SIZE] = {0x12, 0};
    uint8_t invalid[2 + AV_INPUT_BUFFER_PADDING_SIZE] = {0x80, 0};
    int stream = -1, packets = 0, ret = 1;
    if (!p || !c || !pkt || avformat_open_input(&fmt, path, NULL, NULL) < 0) goto done;
    avformat_find_stream_info(fmt, NULL);
    for (unsigned i = 0; i < fmt->nb_streams; i++)
        if (fmt->streams[i]->codecpar->codec_id == AV_CODEC_ID_AV1) { stream = i; break; }
    if (stream < 0 || avcodec_parameters_to_context(c, fmt->streams[stream]->codecpar) < 0) goto done;
    if (corrupt) {
        av_freep(&c->extradata);
        c->extradata = av_mallocz(AV_INPUT_BUFFER_PADDING_SIZE + 1);
        if (!c->extradata) goto done;
        c->extradata[0] = 0x80;
        c->extradata_size = 1;
    }
    printf("extra %d\n", c->extradata_size);
    if (corrupt) parse(&obus, p, c, delimiter, 2, 0);
    while (av_read_frame(fmt, pkt) >= 0) {
        if (pkt->stream_index == stream) {
            ++packets;
            if (corrupt && packets == 2) {
                parse(&obus, p, c, invalid, 1, -1);
                parse(&obus, p, c, delimiter, 2, -1);
            }
            parse(&obus, p, c, pkt->data, pkt->size, pkt->pts);
        }
        av_packet_unref(pkt);
    }
    parse(&obus, p, c, NULL, 0, AV_NOPTS_VALUE);
    ret = !packets;
done:
    ff_av1_packet_uninit(&obus);
    av_packet_free(&pkt);
    avcodec_free_context(&c);
    av_parser_close(p);
    avformat_close_input(&fmt);
    return ret;
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        static const int64_t ticks[] = {0, 1, 2, 4, 1001, (1LL << 32), INT64_MAX / 1000, INT64_MAX};
        static const int64_t units[] = {0, 1, 2, 1000, INT32_MAX, 1LL << 32};
        static const int64_t scale[] = {0, 1, 25, 30000, INT32_MAX, INT64_MAX};
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(ticks); ++i)
            for (unsigned j = 0; j < FF_ARRAY_ELEMS(units); ++j)
                for (unsigned k = 0; k < FF_ARRAY_ELEMS(scale); ++k) {
                    AVRational r = ff_av1_framerate(ticks[i], units[j], scale[k]);
                    printf("%d/%d\n", r.num, r.den);
                }
        return 0;
    }
    av_log_set_level(AV_LOG_QUIET);
    return argc != 2 || trace(argv[1], 0) || trace(argv[1], 1);
}
