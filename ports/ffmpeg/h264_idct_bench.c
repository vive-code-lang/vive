/* Warmed callback and whole-decoder benchmarks against real registered H264DSP. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/h264dsp.h"
#include "libavcodec/h264idct.h"
#include "libavformat/avformat.h"
#include "libavutil/avassert.h"

typedef void Transform(uint8_t *, int16_t *, int);

static uint64_t now(void)
{
    struct timespec t;
    av_assert0(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void describe(void)
{
    /* Resolve these image-relative pointers against this client's own nm map.
     * This identifies the actual chosen routines even with hidden symbols. */
    for (int bits = 8; bits <= 10; bits += 2) {
        H264DSPContext dsp = { 0 };
        ff_h264dsp_init(&dsp, bits, 1);
        printf("%d %" PRIdPTR " %" PRIdPTR "\n", bits,
               (intptr_t)dsp.idct_add - (intptr_t)ff_h264dsp_init,
               (intptr_t)dsp.idct_dc_add - (intptr_t)ff_h264dsp_init);
    }
}

typedef struct {
    int stride;
    uint8_t before[48], after[48];
} Record;

static Record *records(const char *path, int dc, int *count, int *max_stride)
{
    FILE *f = fopen(path, "rb");
    av_assert0(f);
    av_assert0(fseek(f, 0, SEEK_END) == 0);
    long len = ftell(f);
    av_assert0(len > 0 && len % 101 == 0);
    rewind(f);
    Record *r = malloc((len / 101) * sizeof *r);
    *count = *max_stride = 0;
    uint8_t raw[101];
    while (fread(raw, sizeof raw, 1, f) == 1) {
        if (raw[0] != dc)
            continue;
        Record *v = &r[(*count)++];
        v->stride = (int32_t)((uint32_t)raw[1] | (uint32_t)raw[2] << 8 |
                             (uint32_t)raw[3] << 16 | (uint32_t)raw[4] << 24);
        av_assert0(v->stride > 0);
        if (v->stride > *max_stride)
            *max_stride = v->stride;
        memcpy(v->before, raw + 5, 48);
        memcpy(v->after, raw + 53, 48);
    }
    av_assert0(feof(f) && *count);
    fclose(f);
    return r;
}

enum { BATCH = 128 };
typedef struct {
    uint8_t *pixels;
    _Alignas(32) int16_t coeff[16];
    int stride;
} Block;

static void restore(Block *s, const Record *r)
{
    s->stride = r->stride;
    for (int y = 0; y < 4; ++y)
        memcpy(s->pixels + y * s->stride, r->before + 4 * y, 4);
    memcpy(s->coeff, r->before + 16, 32);
}

static void kernel(const char *path, int dc, int portable, int batches)
{
    H264DSPContext dsp = { 0 };
    ff_h264dsp_init(&dsp, 8, 1);
    Transform *fn = dc ? dsp.idct_dc_add : dsp.idct_add;
    if (portable)
        fn = dc ? ff_h264_idct_dc_add_8_c : ff_h264_idct_add_8_c;
    int n, max_stride;
    Record *r = records(path, dc, &n, &max_stride);
    int pitch = (3 * max_stride + 4 + 12 + 31) & ~31;
    uint8_t *arena = aligned_alloc(32, BATCH * pitch);
    av_assert0(arena);
    memset(arena, 0, BATCH * pitch);
    Block work[BATCH];
    for (int j = 0; j < BATCH; ++j)
        work[j].pixels = arena + j * pitch + 4 * (j % 4);
    if (!batches) {
        for (int i = 0; i < n; ++i) {
            Block *b = &work[i % BATCH];
            restore(b, &r[i]);
            fn(b->pixels, b->coeff, b->stride);
            for (int y = 0; y < 4; ++y)
                av_assert0(!memcmp(b->pixels + y * b->stride, r[i].after + 4 * y, 4));
            av_assert0(!memcmp(b->coeff, r[i].after + 16, 32));
        }
        printf("%d\n", n);
    } else {
        uint64_t elapsed = 0;
        int next = 0;
        for (int k = -64; k < batches; ++k) {
            for (int j = 0; j < BATCH; ++j) {
                restore(&work[j], &r[next]);
                if (++next == n)
                    next = 0;
            }
            uint64_t start = now();
            for (int j = 0; j < BATCH; ++j)
                fn(work[j].pixels, work[j].coeff, work[j].stride);
            uint64_t dt = now() - start;
            if (k >= 0)
                elapsed += dt;
        }
        printf("%" PRIu64 " %d\n", elapsed, batches * BATCH);
    }
    free(arena);
    free(r);
}

typedef struct {
    AVCodecContext *ctx;
    AVPacket **packets;
    AVFrame *frame;
    int n, width, height;
} Clip;

static Clip open_clip(const char *path)
{
    AVFormatContext *fmt = NULL;
    av_assert0(avformat_open_input(&fmt, path, NULL, NULL) >= 0);
    av_assert0(avformat_find_stream_info(fmt, NULL) >= 0);
    int stream = av_find_best_stream(fmt, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    av_assert0(stream >= 0);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    Clip clip = { .ctx = avcodec_alloc_context3(codec), .frame = av_frame_alloc() };
    av_assert0(avcodec_parameters_to_context(clip.ctx, fmt->streams[stream]->codecpar) >= 0);
    clip.ctx->thread_count = 1;
    av_assert0(avcodec_open2(clip.ctx, codec, NULL) >= 0);
    clip.width = clip.ctx->width;
    clip.height = clip.ctx->height;
    AVPacket *packet = av_packet_alloc();
    int ret;
    while ((ret = av_read_frame(fmt, packet)) >= 0) {
        if (packet->stream_index == stream) {
            clip.packets = realloc(clip.packets, (clip.n + 1) * sizeof *clip.packets);
            clip.packets[clip.n++] = packet;
            packet = av_packet_alloc();
        } else {
            av_packet_unref(packet);
        }
    }
    av_assert0(ret == AVERROR_EOF && clip.n > 0);
    av_packet_free(&packet);
    avformat_close_input(&fmt);
    return clip;
}

static uint64_t decode_clip(Clip *clip, int *frames)
{
    uint64_t sample = 0;
    avcodec_flush_buffers(clip->ctx);
    *frames = 0;
    for (int i = 0; i <= clip->n; ++i) {
        av_assert0(avcodec_send_packet(clip->ctx, i == clip->n ? NULL : clip->packets[i]) == 0);
        int ret;
        while ((ret = avcodec_receive_frame(clip->ctx, clip->frame)) >= 0) {
            AVFrame *f = clip->frame;
            av_assert0(f->width == clip->width && f->height == clip->height);
            sample += f->data[0][0] + f->data[0][(f->height - 1) * f->linesize[0]];
            ++*frames;
            av_frame_unref(f);
        }
        av_assert0(ret == (i == clip->n ? AVERROR_EOF : AVERROR(EAGAIN)));
    }
    return sample;
}

static void decode(const char *path, int repeats)
{
    Clip clip = open_clip(path);
    int warm_frames, frames;
    uint64_t warm = decode_clip(&clip, &warm_frames), sample = 0;
    uint64_t start = now();
    for (int i = 0; i < repeats; ++i) {
        sample += decode_clip(&clip, &frames);
        av_assert0(frames == warm_frames);
    }
    uint64_t elapsed = now() - start;
    av_assert0(sample == warm * repeats);
    if (repeats)
        printf("%" PRIu64 " %d %" PRIu64 "\n", elapsed, repeats * warm_frames, sample);
    else
        printf("0 %d %" PRIu64 "\n", warm_frames, warm);
    for (int i = 0; i < clip.n; ++i)
        av_packet_free(&clip.packets[i]);
    free(clip.packets);
    av_frame_free(&clip.frame);
    avcodec_free_context(&clip.ctx);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "describe"))
        describe();
    else if (argc == 6 && !strcmp(argv[1], "kernel"))
        kernel(argv[2], atoi(argv[3]), atoi(argv[4]), atoi(argv[5]));
    else if (argc == 4 && !strcmp(argv[1], "decode"))
        decode(argv[2], atoi(argv[3]));
    else
        return 1;
    return 0;
}
