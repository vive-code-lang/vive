/* Exercise the actual libavcodec reader on packets demuxed before counting. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#ifdef VIVE_PROFILE_CLOCK
#include <time.h>
static uint64_t read_ns(clockid_t clock)
{
    struct timespec time;
    if (clock_gettime(clock, &time) != 0)
        exit(5);
    return (uint64_t)time.tv_sec * UINT64_C(1000000000) + time.tv_nsec;
}
#else
#include <valgrind/callgrind.h>
#endif
#include "libavformat/avformat.h"
#include "libavcodec/av1_parse.h"
#include "libavutil/mem.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    AVPacket **packets = NULL;
    int count = 0;
    av_log_set_level(AV_LOG_ERROR);
    for (int f = 2; f < argc; f++) {
        AVFormatContext *fmt = NULL;
        if (avformat_open_input(&fmt, argv[f], NULL, NULL) < 0)
            return 2;
        AVPacket *pkt = av_packet_alloc();
        while (av_read_frame(fmt, pkt) >= 0) {
            AVPacket *keep = av_packet_clone(pkt);
            if (!keep || av_dynarray_add_nofree(&packets, &count, keep) < 0)
                return 3;
            av_packet_unref(pkt);
        }
        av_packet_free(&pkt);
        avformat_close_input(&fmt);
    }
    uint64_t headers = 0, bytes = 0, kinds = 0, payload = 0;
    const int repeats = atoi(argv[1]);
#ifdef VIVE_PROFILE_CLOCK
    uint64_t wall = read_ns(CLOCK_MONOTONIC_RAW);
    uint64_t cpu = read_ns(CLOCK_THREAD_CPUTIME_ID);
#else
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
#endif
    for (int r = 0; r < repeats; r++) {
        for (int i = 0; i < count; i++) {
            AVPacket *pkt = packets[i];
            for (int pos = 0; pos < pkt->size;) {
                AV1OBU obu;
                int n = ff_av1_extract_obu(&obu, pkt->data + pos, pkt->size - pos, NULL);
                if (n < 1)
                    return 4;
                headers++;bytes += n;payload += obu.size;kinds += obu.type;
                pos += n;
            }
        }
    }
#ifdef VIVE_PROFILE_CLOCK
    cpu = read_ns(CLOCK_THREAD_CPUTIME_ID) - cpu;
    wall = read_ns(CLOCK_MONOTONIC_RAW) - wall;
    printf("%" PRIu64 " %" PRIu64 " ", wall, cpu);
#else
    CALLGRIND_STOP_INSTRUMENTATION;
#endif
    printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",count,headers,bytes,payload,kinds);
    for (int i = 0; i < count; i++)av_packet_free(&packets[i]);
    av_free(packets);
    return 0;
}

