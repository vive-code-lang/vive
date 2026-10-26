/* Test-only replacements on ffprobe.c's call sites, not inside any FFmpeg library. */
#include <stdio.h>
#include <stdlib.h>
#include <libavformat/avformat.h>

static unsigned allocations, frees, reads, unrefs, nonempty_unrefs, eof;

static void report(void)
{
    fprintf(stderr, "STOCK_PACKET %u %u %u %u %u %u\n", allocations, frees, reads, unrefs, nonempty_unrefs, eof);
}

AVPacket *count_packet_alloc(void)
{
    AVPacket *pkt = av_packet_alloc();
    if (pkt && allocations++ == 0)
        atexit(report);
    return pkt;
}

void count_packet_free(AVPacket **pkt)
{
    frees += *pkt != NULL;
    av_packet_free(pkt);
}

int count_read_frame(AVFormatContext *ctx, AVPacket *pkt)
{
    int code = av_read_frame(ctx, pkt);
    reads += code >= 0;
    eof += code == AVERROR_EOF;
    return code;
}

void count_packet_unref(AVPacket *pkt)
{
    unrefs++;
    nonempty_unrefs += pkt->buf || pkt->data || pkt->side_data_elems;
    av_packet_unref(pkt);
}
