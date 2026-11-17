/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/crc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

/* Exercise the packet path through public FFmpeg send/receive. */
static void drain(AVCodecContext *c, AVFrame *frame)
{
    const AVCRC *table = av_crc_get_table(AV_CRC_32_IEEE_LE);
    int rc;
    while ((rc = avcodec_receive_frame(c, frame)) == 0) {
        printf("frame %d %d %d %" PRId64, frame->width, frame->height, frame->pict_type, frame->pts);
        for (int i = 0; i < 3; ++i) {
            int w = i ? (frame->width + 1) / 2 : frame->width;
            int h = i ? (frame->height + 1) / 2 : frame->height;
            uint32_t sum = 0;
            for (int y = 0; y < h; ++y)
                sum = av_crc(table, sum, frame->data[i] + (ptrdiff_t)y * frame->linesize[i], w);
            printf(" %08" PRIx32, sum);
        }
        putchar('\n');
        av_frame_unref(frame);
    }
    printf("receive %d\n", rc);
}

static uint32_t offset(const uint8_t *entry)
{
    return AV_RL32(entry) == 1 ? AV_RL32(entry + 4) : AV_RB32(entry + 4);
}

static void put_bits(uint8_t *data, int *at, unsigned count, unsigned value)
{
    while (count--) {
        data[*at / 8] |= (value >> count & 1U) << (7 - *at % 8);
        ++*at;
    }
}

static int mutate(AVPacket *pkt, const char *mode, int is_rv40)
{
    if (av_packet_make_writable(pkt) < 0 || pkt->size < 9)
        return 0;
    int count = pkt->data[0] + 1, base = 1 + count * 8;
    if (base > pkt->size)
        return 0;
    if (count == 1 && (!strcmp(mode, "next-offset") || !strcmp(mode, "lookahead"))) {
        int payload = pkt->size - base, extra = FFMIN(16, payload);
        if (extra == 0 || av_grow_packet(pkt, 8 + extra) < 0) return 0;
        memmove(pkt->data + base + 8, pkt->data + base, payload);
        base += 8;
        memcpy(pkt->data + base + payload, pkt->data + base, extra);
        count = 2;
        pkt->data[0] = 1;
        AV_WL32(pkt->data + 9, 1);
        AV_WL32(pkt->data + 13, payload);
    }
    if (!strcmp(mode, "endian")) {
        for (int i = 0; i < count; ++i) {
            uint8_t *p = pkt->data + 1 + 8 * i;
            uint32_t old = offset(p);
            if (AV_RL32(p) == 1) {
                AV_WL32(p, 0);
                AV_WB32(p + 4, old);
            } else {
                AV_WL32(p, 1);
                AV_WL32(p + 4, old);
            }
        }
    } else if (!strcmp(mode, "short-directory")) {
        av_shrink_packet(pkt, 7);
        pkt->data[0] = 255;
    } else if (!strcmp(mode, "first-offset")) {
        AV_WB32(pkt->data + 5, UINT32_MAX);
    } else if (!strcmp(mode, "next-offset")) {
        if (count < 2) return 0;
        AV_WB32(pkt->data + 13, UINT32_MAX);
    } else if (!strcmp(mode, "lookahead")) {
        if (count < 2) return 0;
        uint32_t next = offset(pkt->data + 9);
        if (next >= (unsigned)(pkt->size - base)) return 0;
        pkt->data[base + next] |= 0xe0;
    } else if (!strcmp(mode, "short-tail")) {
        if (pkt->size == base) return 0;
        av_shrink_packet(pkt, base + (pkt->size - base) / 2);
    } else if ((!strcmp(mode, "resize") || !strcmp(mode, "resize-failure")) && is_rv40) {
        /* An intra slice referring to the standard 160 x 120 resolution. */
        if (pkt->size < 32) return 0;
        av_shrink_packet(pkt, 32);
        memset(pkt->data, 0, pkt->size);
        AV_WL32(pkt->data + 1, 1);
        int bit = 0;
        uint8_t *data = pkt->data + 9;
        put_bits(data,&bit,3,0); put_bits(data,&bit,5,12); put_bits(data,&bit,5,0);
        put_bits(data,&bit,13,73); put_bits(data,&bit,3,0); put_bits(data,&bit,3,0);
        put_bits(data,&bit,7,0);
    } else {
        return 0;
    }
    return 1;
}

int main(int argc, char **argv)
{
    if (argc != 5) return 2;
    AVFormatContext *fmt = NULL;
    AVPacket *packet = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    const AVCodec *codec;
    const char *mode = argv[2];
    av_log_set_level(AV_LOG_QUIET);
    if (avformat_open_input(&fmt, argv[1], NULL, NULL) < 0) return 2;
    int stream = av_find_best_stream(fmt, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    if (stream < 0) return 2;
    AVCodecContext *c = avcodec_alloc_context3(codec);
    if (!c || avcodec_parameters_to_context(c, fmt->streams[stream]->codecpar) < 0) return 2;
    int rv40 = c->codec_id == AV_CODEC_ID_RV40;
    c->thread_count = atoi(argv[3]);
    c->thread_type = FF_THREAD_FRAME;
    c->skip_frame = atoi(argv[4]);
    c->sample_aspect_ratio = (AVRational){ 4, 3 };
    if (avcodec_open2(c, codec, NULL) < 0) return 2;
    int video = 0, applied = 0;
    while (strcmp(mode, "empty") && (!strcmp(mode, "full") || video < 24) && av_read_frame(fmt, packet) >= 0) {
        if (packet->stream_index == stream) {
            int prior = applied;
            ++video;
            if (!strcmp(mode, "missing-reference") && !applied) {
                int base = 1 + 8 * (1 + packet->data[0]);
                int first = packet->size >= base ? (int)offset(packet->data + 1) : -1;
                if (first < 0 || first >= packet->size - base ||
                    ((packet->data[base + first] >> (rv40 ? 5 : 3)) & 3) != 3) {
                    av_packet_unref(packet);
                    continue;
                }
                applied = 1;
            } else if (strcmp(mode, "clean") && strcmp(mode, "full") &&
                       (!strcmp(mode, "endian") || (!applied && video >= 5))) {
                applied += mutate(packet, mode, rv40);
            }
            int fail_alloc = !prior && applied && !strcmp(mode, "resize-failure");
            if (fail_alloc) av_max_alloc(1024);
            int rc = avcodec_send_packet(c, packet);
            printf("send %d %d %d %d %d %d\n", video, rc, c->width, c->height,
                   c->sample_aspect_ratio.num, c->sample_aspect_ratio.den);
            drain(c, frame);
            if (fail_alloc) av_max_alloc(INT_MAX);
        }
        av_packet_unref(packet);
    }
    printf("flush %d\n", avcodec_send_packet(c, NULL));
    drain(c, frame);
    printf("modified %d\n", applied);
    avcodec_free_context(&c);
    av_frame_free(&frame);
    av_packet_free(&packet);
    avformat_close_input(&fmt);
    return strcmp(mode, "clean") && strcmp(mode, "empty") && strcmp(mode, "full") && !applied;
}
