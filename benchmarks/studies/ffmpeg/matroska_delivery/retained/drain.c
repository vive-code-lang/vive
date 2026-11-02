/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avformat.h"

static int64_t clock_ns(clockid_t id)
{
    struct timespec ts;
    clock_gettime(id, &ts);
    return ts.tv_sec * INT64_C(1000000000) + ts.tv_nsec;
}

static void packet(const char *tag, const AVPacket *pkt)
{
    printf("%s %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d %d ",
           tag, pkt->stream_index, pkt->pts, pkt->dts, pkt->duration, pkt->pos,
           pkt->flags, pkt->size, pkt->side_data_elems);
    for (int i = 0; i < pkt->size; ++i) printf("%02x", pkt->data[i]);
    for (int i = 0; i < pkt->side_data_elems; ++i) {
        const AVPacketSideData *sd = &pkt->side_data[i];
        printf(" %d:", sd->type);
        for (size_t j = 0; j < sd->size; ++j) printf("%02x", sd->data[j]);
    }
    putchar('\n');
}

int main(int argc, char **argv)
{
    if (argc != 3 && argc != 4) return 2;
    int bench = !strcmp(argv[1], "bench"), repeat = bench && argc == 4 ? atoi(argv[3]) : 1;
    if (repeat <= 0 || (!bench && strcmp(argv[1], "dump"))) return 2;
    uint64_t cpu = 0, wall = 0, packets = 0, bytes = 0;
    for (int pass = 0; pass < repeat; ++pass) {
        AVFormatContext *fmt = NULL;
        AVPacket *pkt = av_packet_alloc(), *held = av_packet_alloc();
        int ret, ok = 0;
        if (!pkt || !held || avformat_open_input(&fmt, argv[2], NULL, NULL) < 0)
            goto close;
        /* No prefetched packet buffer from avformat_find_stream_info. */
        fmt->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
        uint64_t cpu_start = clock_ns(CLOCK_THREAD_CPUTIME_ID), wall_start = clock_ns(CLOCK_MONOTONIC);
        while ((ret = av_read_frame(fmt, pkt)) >= 0) {
            if (!bench) {
                if (!packets && av_packet_ref(held, pkt) < 0) goto close;
                packet("packet", pkt);
            }
            ++packets;
            bytes += pkt->size;
            av_packet_unref(pkt);
        }
        wall += clock_ns(CLOCK_MONOTONIC) - wall_start;
        cpu += clock_ns(CLOCK_THREAD_CPUTIME_ID) - cpu_start;
        if (ret != AVERROR_EOF || av_read_frame(fmt, pkt) != AVERROR_EOF) goto close;
        if (!bench && held->buf) {
            avformat_close_input(&fmt);
            packet("held", held);
        }
        ok = 1;
close:
        avformat_close_input(&fmt);
        av_packet_free(&pkt);
        av_packet_free(&held);
        if (!ok) return 1;
    }
    if (bench) printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n", packets, bytes, cpu, wall);
    return 0;
}
