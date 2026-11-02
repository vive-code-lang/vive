#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"

#include "queue_observation.h"

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    AVFormatContext *fmt = NULL;
    AVPacket *packet = av_packet_alloc();
    if (!packet || avformat_open_input(&fmt, argv[1], NULL, NULL) < 0)
        return 1;
    fmt->flags |= AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    unsigned read = 0, limit = atoi(argv[2]);
    int ret = 0;
    while ((!limit || read < limit) && (ret = av_read_frame(fmt, packet)) >= 0) {
        ++read;
        av_packet_unref(packet);
    }
    if (!limit && (ret != AVERROR_EOF || av_read_frame(fmt, packet) != AVERROR_EOF))
        return 1;
    avformat_close_input(&fmt);
    av_packet_free(&packet);
    struct QueueMetrics m = mkv_queue_metrics;
    printf("%u %u %u %u %u %u %u\n", read, m.pushes, m.pops, m.empty_polls, m.cleared, m.peak, m.depth);
    return read != m.pops || m.pushes != m.pops + m.cleared || m.depth != 0;
}
