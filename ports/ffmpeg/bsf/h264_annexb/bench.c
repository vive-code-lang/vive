/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavcodec/bsf.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

#ifndef FILTER_NAME
#if defined(ANNEXB_TEST_VVC)
#define FILTER_CODEC AV_CODEC_ID_VVC
#define FILTER_NAME "vvc_mp4toannexb"
#elif defined(ANNEXB_TEST_HEVC)
#define FILTER_CODEC AV_CODEC_ID_HEVC
#define FILTER_NAME "hevc_mp4toannexb"
#else
#define FILTER_CODEC AV_CODEC_ID_H264
#define FILTER_NAME "h264_mp4toannexb"
#endif
#endif

static uint64_t clock_ns(void)
{
    struct timespec now;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &now);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

/* Reuse original refcounted packets, but call the genuine public send/receive
 * interface and release every result inside the timed interval. */
int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    AVFormatContext *format = NULL;
    if (avformat_open_input(&format, argv[1], NULL, NULL) < 0)
        return 2;
    int video = -1;
    for (unsigned i = 0; i < format->nb_streams; ++i) {
        if (format->streams[i]->codecpar->codec_id == FILTER_CODEC) {
            video = i;
            break;
        }
    }
    if (video < 0)
        return 2;
    AVBSFContext *filter = NULL;
    if (av_bsf_alloc(av_bsf_get_by_name(FILTER_NAME), &filter) < 0)
        return 2;
    AVStream *st = format->streams[video];
    filter->time_base_in = st->time_base;
    if (avcodec_parameters_copy(filter->par_in, st->codecpar) < 0 || av_bsf_init(filter) < 0)
        return 2;
    AVPacket **packets = NULL, *p = av_packet_alloc(), *out = av_packet_alloc();
    int count = 0;
    uint64_t bytes = 0;
    while (av_read_frame(format, p) >= 0) {
        if (p->stream_index == video) {
            AVPacket *copy = av_packet_clone(p);
            av_dynarray_add(&packets, &count, copy);
            bytes += p->size;
        }
        av_packet_unref(p);
    }
    avformat_close_input(&format);
    if (!count || !bytes)
        return 2;
    unsigned loops = (strtoull(argv[2],NULL,10) + bytes - 1) / bytes;
    uint64_t start = clock_ns(), total = 0, witness = 0, outputs = 0;
    for (unsigned loop = 0; loop < loops; ++loop) {
        av_bsf_flush(filter);
        for (int k = 0; k < count; ++k) {
            if (av_packet_ref(p, packets[k]) < 0 || av_bsf_send_packet(filter, p) < 0)
                return 3;
            int rc;
            while ((rc = av_bsf_receive_packet(filter, out)) >= 0) {
                if (out->size)
                    witness += out->data[0] + out->data[out->size-1];
                total += out->size;
                ++outputs;
                av_packet_unref(out);
            }
            if (rc != AVERROR(EAGAIN))
                return 3;
        }
    }
    uint64_t elapsed = clock_ns() - start;
    printf("%"PRIu64" %u %d %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
           elapsed, loops, count, bytes, outputs, total, witness);
    for (int i=0; i<count; ++i)
        av_packet_free(&packets[i]);
    av_free(packets);
    av_packet_free(&out);
    av_packet_free(&p);
    av_bsf_free(&filter);
    return 0;
}
