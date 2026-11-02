/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "libavformat/avformat.h"
#include "libavutil/log.h"

static uint64_t now(void)
{
    struct timespec stamp;
    clock_gettime(CLOCK_MONOTONIC_RAW, &stamp);
    return (uint64_t)stamp.tv_sec * 1000000000 + stamp.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 1;
    const AVInputFormat *mp3 = av_find_input_format("mp3");
    int count = atoi(argv[2]);
    uint64_t elapsed = 0, streams = 0;
    int64_t position = 0;
    av_log_set_level(AV_LOG_ERROR);
    for (int i = 0; i < count; ++i) {
        AVFormatContext *format = NULL;
        uint64_t start = now();
        if (avformat_open_input(&format, argv[1], mp3, NULL) < 0) return 2;
        elapsed += now() - start;
        streams += format->nb_streams;
        position += avio_tell(format->pb);
        avformat_close_input(&format);
    }
    printf("%" PRIu64 " %" PRIu64 " %" PRId64 "\n", elapsed, streams, position);
    return 0;
}
