/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Feed the registered codec signed plane strides and hold its AVPackets past close. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/avcodec.h"
#include "libavutil/buffer.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

typedef struct { void *map; size_t size; } Guard;

static void release(void *opaque, uint8_t *data)
{
    Guard *g = opaque;
    munmap(g->map, g->size);
    free(g);
}

static AVBufferRef *guarded(size_t size, int before)
{
    const size_t page = sysconf(_SC_PAGESIZE);
    const size_t pages = (size + page - 1) / page * page;
    Guard *g = malloc(sizeof(*g));
    g->size = pages + 2 * page;
    g->map = mmap(NULL, g->size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (g->map == MAP_FAILED)
        exit(2);
    uint8_t *first = (uint8_t *)g->map + page;
    if (mprotect(first, pages, PROT_READ | PROT_WRITE))
        exit(2);
    return av_buffer_create(before ? first : first + pages - size, size, release, g, 0);
}

static void fill(AVFrame *f, int n, int flip, int tight)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f->format);
    const int planar = !!(d->flags & AV_PIX_FMT_FLAG_PLANAR);
    for (int c = 0; c < (planar ? 3 : 1); c++) {
        const int width = c ? AV_CEIL_RSHIFT(f->width, d->log2_chroma_w) : f->width;
        const int height = c ? AV_CEIL_RSHIFT(f->height, d->log2_chroma_h) : f->height;
        const int bytes = width * (planar ? 1 : d->comp[0].step);
        const int stride = tight ? bytes : FFALIGN(bytes + 7, 32);
        const size_t size = (size_t)stride * (height + (tight ? 0 : 3));
        AVBufferRef *buffer = tight ? guarded(size, flip) : av_buffer_alloc(size);
        if (!buffer)
            exit(2);
        memset(buffer->data, 91 + 7*c, size);
        f->buf[c] = buffer;
        f->data[c] = buffer->data + (tight ? 0 : stride) + (flip ? (height - 1) * stride : 0);
        f->linesize[c] = flip ? -stride : stride;
        for (int y = 0; y < height; y++) {
            uint8_t *row = f->data[c] + (ptrdiff_t)y * f->linesize[c];
            for (int x = 0; x < bytes; x++)
                row[x] = 23 + 47*c + 7*x + 113*y + 37*n + (n == 2 ? x*y : 0);
        }
    }
}

static void word(int32_t value)
{
    uint8_t b[4];
    AV_WL32(b, value);
    fwrite(b, 1, sizeof(b), stdout);
}

int main(int argc, char **argv)
{
    if (argc != 10)
        return 1;
    const AVCodec *codec = avcodec_find_encoder(AV_CODEC_ID_LJPEG);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->pix_fmt = av_get_pix_fmt(argv[1]);
    ctx->width = atoi(argv[2]);
    ctx->height = atoi(argv[3]);
    int predictor = atoi(argv[4]), flip = atoi(argv[5]), tight = atoi(argv[6]);
    int strict = atoi(argv[7]), full = atoi(argv[8]), icc = atoi(argv[9]);
    ctx->strict_std_compliance = strict;
    ctx->color_range = full ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    ctx->time_base = (AVRational){ 1, 25 };
    ctx->sample_aspect_ratio = (AVRational){ 100000, 99999 };
    ctx->thread_count = 1;
    ctx->flags |= AV_CODEC_FLAG_BITEXACT;
    av_log_set_level(AV_LOG_QUIET);
    if (av_opt_set_int(ctx->priv_data, "pred", predictor, 0) < 0)
        return 2;
    int rc = avcodec_open2(ctx, codec, NULL);
    word(rc);
    if (rc < 0) {
        avcodec_free_context(&ctx);
        return ferror(stdout);
    }
    int status[3];
    AVPacket *packets[3] = { 0 };
    for (int n = 0; n < 3; n++) {
        AVFrame *f = av_frame_alloc();
        f->format = ctx->pix_fmt;
        f->width = ctx->width;
        f->height = ctx->height;
        f->color_range = ctx->color_range;
        f->pts = 101 + 7*n;
        if (n)
            f->flags |= AV_FRAME_FLAG_INTERLACED;
        if (n == 2)
            f->flags |= AV_FRAME_FLAG_TOP_FIELD_FIRST;
        fill(f, n, flip, tight);
        if (n == 1 && icc) {
            AVFrameSideData *side = av_frame_new_side_data(f, AV_FRAME_DATA_ICC_PROFILE, icc);
            if (!side)
                return 2;
            for (int i = 0; i < icc; i++)
                side->data[i] = i*13 + 33;
        }
        status[n] = avcodec_send_frame(ctx, f);
        av_frame_free(&f);
        if (status[n] >= 0) {
            packets[n] = av_packet_alloc();
            status[n] = avcodec_receive_packet(ctx, packets[n]);
        }
    }
    word(avcodec_send_frame(ctx, NULL));
    AVPacket *eof = av_packet_alloc();
    word(avcodec_receive_packet(ctx, eof));
    av_packet_free(&eof);
    avcodec_free_context(&ctx);
    for (int n = 0; n < 3; n++) {
        word(status[n]);
        if (!status[n]) {
            word(packets[n]->pts);
            word(packets[n]->dts);
            word(packets[n]->flags);
            word(packets[n]->size);
            fwrite(packets[n]->data, 1, packets[n]->size, stdout);
        }
        av_packet_free(&packets[n]);
    }
    return ferror(stdout);
}
