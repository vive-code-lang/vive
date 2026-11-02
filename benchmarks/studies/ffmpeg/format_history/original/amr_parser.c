#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

typedef struct {
    uint64_t calls, frames, bytes, duration, rates;
} Totals;

static int consume(AVCodecParserContext *s, AVCodecContext *c, const uint8_t *data,
                   int n, int pos, Totals *t)
{
    uint8_t *packet;
    int size;
    int used = av_parser_parse2(s, c, &packet, &size, data, n, pos, pos, pos);
    ++t->calls;
    if (size) {
        ++t->frames;
        t->bytes += size;
        t->duration += s->duration;
        t->rates += c->bit_rate;
    }
    return used;
}

static void one(enum AVCodecID id, int channels, const uint8_t *data, int n,
                int chunk, uint8_t *scratch, Totals *totals)
{
    AVCodecParserContext *parser = av_parser_init(id);
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    codec->codec_id = id;
    av_channel_layout_default(&codec->ch_layout, channels);
    for (int pos = 0; pos < n;) {
        int len = FFMIN(chunk, n - pos);
        memcpy(scratch, data + pos, len);
        memset(scratch + len, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        int at = 0;
        do {
            int used = consume(parser, codec, scratch + at, len - at, pos + at, totals);
            if (used < 0 || used > len - at)
                exit(4);
            at += used;
        } while (at < len);
        pos += len;
    }
    consume(parser, codec, NULL, 0, n, totals);
    consume(parser, codec, NULL, 0, n, totals);
    av_parser_close(parser);
    avcodec_free_context(&codec);
}

static uint64_t now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 6)
        return 2;
    enum AVCodecID id = !strcmp(argv[1], "nb") ? AV_CODEC_ID_AMR_NB : AV_CODEC_ID_AMR_WB;
    int chans=atoi(argv[2]), chunk=atoi(argv[3]), loops=atoi(argv[4]);
    FILE *f=fopen(argv[5],"rb");
    fseek(f,0,SEEK_END);
    int n=ftell(f);
    rewind(f);
    uint8_t *data=av_malloc(n), *scratch=av_malloc(chunk+AV_INPUT_BUFFER_PADDING_SIZE);
    if (fread(data,1,n,f) != (size_t)n)
        return 3;
    fclose(f);
    Totals warm={0}, timed={0};
    one(id,chans,data,n,chunk,scratch,&warm);
    uint64_t start=now();
    for(int i=0;i<loops;i++)
        one(id,chans,data,n,chunk,scratch,&timed);
    uint64_t elapsed=now()-start;
    if (timed.bytes!=warm.bytes*loops || timed.frames!=warm.frames*loops)
        return 5;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           timed.calls,timed.frames,timed.bytes,timed.duration,timed.rates,elapsed);
    av_free(scratch);av_free(data);
    return 0;
}
