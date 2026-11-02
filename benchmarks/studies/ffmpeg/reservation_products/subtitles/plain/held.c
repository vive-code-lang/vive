#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/mem.h>
#include <libavutil/opt.h>

static void require(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static int64_t now(void)
{
    struct timespec ts;
    require(!clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts), "thread clock");
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

static AVCodecContext *open_decoder(const char *name)
{
    const AVCodec *decoder = avcodec_find_decoder_by_name(name);
    require(decoder != NULL, "decoder registration");
    AVCodecContext *ctx = avcodec_alloc_context3(decoder);
    require(ctx != NULL, "decoder context");
    require(av_opt_set_int(ctx->priv_data, "keep_ass_markup", 0, 0) == 0, "keep_ass_markup");
    ctx->pkt_timebase = (AVRational){1, 1000};
    ctx->sub_charenc_mode = FF_SUB_CHARENC_MODE_IGNORE;
    require(avcodec_open2(ctx, decoder, NULL) == 0, "open decoder");
    return ctx;
}

static void put32(uint32_t value)
{
    uint8_t word[4];
    AV_WL32(word, value);
    fwrite(word, 1, sizeof(word), stdout);
}

static void capture(const AVSubtitle *subtitle)
{
    uint8_t pts[8];
    AV_WL64(pts, (uint64_t)subtitle->pts);
    fwrite(pts, 1, sizeof(pts), stdout);
    put32(subtitle->format);
    put32(subtitle->start_display_time);
    put32(subtitle->end_display_time);
    put32(subtitle->num_rects);
    for (unsigned i = 0; i < subtitle->num_rects; ++i) {
        const AVSubtitleRect *r = subtitle->rects[i];
        put32(r->type);
        put32(r->flags);
        put32(r->x); put32(r->y); put32(r->w); put32(r->h);
        size_t n = strlen(r->ass);
        put32(n);
        fwrite(r->ass, 1, n, stdout);
    }
}

int main(int argc, char **argv)
{
    require(argc == 6, "usage: held time|capture DECODER BYTES CALLS STYLE");
    int recording = !strcmp(argv[1], "capture");
    AVCodecContext *ctx = open_decoder(argv[2]);
    unsigned n = atoi(argv[3]), calls = atoi(argv[4]), style = atoi(argv[5]);
    static const uint8_t text[] = "a plain mixed-language event \xc3\xa9 \xe4\xb8\xad";
    static const uint8_t mixed[] = "plain {x}\\N \\n | \r\n \xe2\x81\xa0";
    const uint8_t *sequence = style ? mixed : text;
    size_t width = style ? sizeof(mixed)-1 : sizeof(text)-1;
    uint8_t *bytes = av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);
    require(bytes != NULL, "packet allocation");
    for (unsigned i = 0; i < n; ++i)
        bytes[i] = sequence[i % width];
    if (!style)
        memset(bytes+n-(n%width), 'x', n%width);

    AVPacket packet = {.data=bytes, .size=n};
    uint64_t sum = 0;
    int64_t start = now();
    for (unsigned i = 0; i < calls; ++i) {
        AVSubtitle subtitle = {0};
        int got;
        require(avcodec_decode_subtitle2(ctx, &subtitle, &got, &packet) == (int)n && got,
                "published subtitle");
        sum += strlen(subtitle.rects[0]->ass);
        if (recording)
            capture(&subtitle);
        avsubtitle_free(&subtitle);
    }
    if (!recording)
        printf("%"PRId64" %"PRIu64"\n", now()-start, sum);
    require(!ferror(stdout), "subtitle output");
    av_free(bytes);
    avcodec_free_context(&ctx);
    return 0;
}
