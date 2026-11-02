/* Exercise the installed SoX callbacks and libavformat's public packet ownership. */
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static int fail_stream, stream_calls, dict_fail, dict_calls;
int __real_av_dict_set(AVDictionary **, const char *, const char *, int);
int __wrap_av_dict_set(AVDictionary **dst, const char *key, const char *value, int flags)
{
    if (dict_fail && !strcmp(key, "comment") && (flags & AV_DICT_DONT_STRDUP_VAL)) {
        dict_calls++;
        av_free((void *)value);
        return AVERROR(ENOMEM);
    }
    return __real_av_dict_set(dst, key, value, flags);
}
AVStream *__real_avformat_new_stream(AVFormatContext *, const AVCodec *);
AVStream *__wrap_avformat_new_stream(AVFormatContext *ctx, const AVCodec *codec)
{
    stream_calls++;
    return fail_stream ? NULL : __real_avformat_new_stream(ctx, codec);
}

typedef struct {
    const uint8_t *bytes;
    int size, at, limit;
} Input;

static int get_bytes(void *opaque, uint8_t *dst, int n)
{
    Input *in = opaque;
    if (in->at == in->size)
        return AVERROR_EOF;
    if (n > in->limit)
        n = in->limit;
    if (n > in->size - in->at)
        n = in->size - in->at;
    memcpy(dst, in->bytes + in->at, n);
    in->at += n;
    return n;
}

static uint8_t *read_file(const char *path, int *size)
{
    FILE *f = fopen(path, "rb");
    fseek(f, 0, SEEK_END);
    *size = ftell(f);
    rewind(f);
    uint8_t *p = av_mallocz(*size + AVPROBE_PADDING_SIZE);
    if (fread(p, 1, *size, f) != (size_t)*size)
        exit(2);
    fclose(f);
    return p;
}

static int read_header(const FFInputFormat *fmt, const uint8_t *src, int size, int chunk, int print)
{
    Input input = { src, size, 0, chunk };
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *pb = avio_alloc_context(av_malloc(256), 256, 0, &input, get_bytes, NULL, NULL);
    s->iformat = &fmt->p;
    s->pb = pb;
    if (print) {
        av_dict_set(&s->metadata,"retained","untouched",0);
        av_dict_set(&s->metadata,"comment","original",0);
    }
    int rc = fmt->read_header(s);
    if (print) {
        AVCodecParameters *par = s->nb_streams ? s->streams[0]->codecpar : NULL;
        printf("%d %u %d %d %d %d %d %"PRId64" %d\n", rc, s->nb_streams,
               par ? (int)par->codec_id : 0, par ? par->sample_rate : 0,
               par ? par->ch_layout.nb_channels : 0, par ? par->bits_per_coded_sample : 0,
               par ? par->block_align : 0, avio_tell(pb), stream_calls);
        const AVDictionaryEntry *tag=av_dict_get(s->metadata,"comment",NULL,0);
        const AVDictionaryEntry *other=av_dict_get(s->metadata,"retained",NULL,0);
        printf("%s|%s|%d\n",tag ? tag->value : "-",other ? other->value : "-",dict_calls);
    }
    int observed = rc ? rc : s->streams[0]->codecpar->block_align;
    avformat_free_context(s);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    return observed;
}

static uint64_t now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

static int retain(const char *path)
{
    AVFormatContext *s = NULL;
    AVPacket *held = av_packet_alloc(), *next = av_packet_alloc();
    if (avformat_open_input(&s, path, av_find_input_format("sox"), NULL) < 0 ||
        av_read_frame(s, held) < 0)
        return 2;
    int64_t t[] = { 97, 6197, 0 };
    for (size_t i = 0; i < sizeof(t) / sizeof(*t); i++) {
        int rc = av_seek_frame(s, 0, t[i], AVSEEK_FLAG_BACKWARD);
        if (rc < 0 || av_read_frame(s, next) < 0)
            return 3;
        printf("seek %"PRId64" %"PRId64" %"PRId64" %d %u\n", t[i], next->pos, next->pts, next->size, next->data[0]);
        av_packet_unref(next);
    }
    avformat_close_input(&s);
    printf("held %"PRId64" %d %u %u\n", held->pos, held->size, held->data[0], held->data[held->size - 1]);
    av_packet_free(&next);
    av_packet_free(&held);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    const FFInputFormat *fmt = ffifmt(av_find_input_format("sox"));
    if (!strcmp(argv[1], "retain"))
        return retain(argv[2]);
    int length = 0;
    uint8_t *data = read_file(argv[2], &length);
    if (!strcmp(argv[1], "probe")) {
        /* Public callers provide FFmpeg's probe padding, all zero after buf_size. */
        AVProbeData p = { .filename = "", .buf = data, .buf_size = length };
        printf("%d\n", fmt->read_probe(&p));
    } else if (!strcmp(argv[1], "bench")) {
        int n = atoi(argv[3]);
        uint64_t start = now();
        int64_t sum = 0;
        for (int i = 0; i < n; i++)
            sum += read_header(fmt, data, length, 256, 0);
        printf("%"PRIu64" %"PRId64"\n", now() - start, sum);
    } else {
        int round_mode[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
        fesetround(round_mode[atoi(argv[4])]);
        fail_stream = atoi(argv[5]) == 1;
        dict_fail = atoi(argv[5]) == 2;
        read_header(fmt, data, length, atoi(argv[3]), 1);
    }
    av_free(data);
    return 0;
}
