/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The candidate's declared AVBuffer ends at the last active byte, next to
 * an inaccessible page. The stock oracle gets padded, positive-pitch rows. */
#define _GNU_SOURCE
#include "config.h"
#ifndef CONFIG_LIBVIVE_SWSCALE_GRAPH
#define CONFIG_LIBVIVE_SWSCALE_GRAPH 0
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

typedef struct Window { void *base; size_t mapped; } Window;

static void release(void *opaque, uint8_t *data)
{
    Window *w = opaque;
    munmap(w->base, w->mapped); free(w);
}

static AVFrame *picture(enum AVPixelFormat fmt, int width, int height, int invert,
                        int pad, int tight, int output)
{
    long page = sysconf(_SC_PAGESIZE);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    AVFrame *f = av_frame_alloc();
    if (!f) abort();
    f->format = fmt; f->width = width; f->height = height;
    f->colorspace = desc->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
    f->color_range = desc->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    f->color_primaries = AVCOL_PRI_BT709; f->color_trc = AVCOL_TRC_BT709;
    for (int p = 0; p < av_pix_fmt_count_planes(fmt); p++) {
        int bytes = av_image_get_linesize(fmt, width, p);
        int rows = p == 1 || p == 2 ? AV_CEIL_RSHIFT(height, desc->log2_chroma_h) : height;
        int pitch = bytes + pad;
        size_t span = (size_t)(rows - 1) * pitch + (tight ? bytes : pitch + 128);
        size_t body = (span + page - 1) / page * page;
        Window *w = malloc(sizeof(*w));
        if (!w) abort();
        w->mapped = body + 2 * page;
        w->base = mmap(NULL, w->mapped, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
        uint8_t *valid = (uint8_t *)w->base + page;
        if (w->base == MAP_FAILED || mprotect(valid, body, PROT_READ | PROT_WRITE)) abort();
        uint8_t *low = valid + body - span;
        f->buf[p] = av_buffer_create(low, span, release, w, 0);
        if (!f->buf[p]) abort();
        f->data[p] = low + (invert ? (ptrdiff_t)(rows - 1) * pitch : 0);
        f->linesize[p] = invert ? -pitch : pitch;
        memset(low, 0xa5, span);
        if (!output)
            for (int y = 0; y < rows; y++)
                for (int x = 0; x < bytes; x++)
                    f->data[p][(ptrdiff_t)y * f->linesize[p] + x] = x * 23 + y * 47 + p * 61 + 13;
    }
    return f;
}

/* Three planes occupy different windows of each physical row in one
 * AVBufferRef. Their pitch includes pixels belonging to the other planes. */
static AVFrame *shared(int width, int height, int invert, int output)
{
    AVFrame *f = av_frame_alloc();
    if (!f) abort();
    int pitch = (width + 7) * 3;
    f->buf[0] = av_buffer_alloc((size_t)height * pitch);
    if (!f->buf[0]) abort();
    memset(f->buf[0]->data, 0xa5, f->buf[0]->size);
    f->format = AV_PIX_FMT_GBRP; f->width = width; f->height = height;
    f->color_range = AVCOL_RANGE_JPEG; f->colorspace = AVCOL_SPC_RGB;
    f->color_primaries = AVCOL_PRI_BT709; f->color_trc = AVCOL_TRC_BT709;
    for (int p = 0; p < 3; p++) {
        int place = !output && p ? 3 - p : p;
        f->linesize[p] = invert ? -pitch : pitch;
        f->data[p] = f->buf[0]->data + place * (width + 7) + (invert ? (height - 1) * pitch : 0);
        if (!output)
            for (int y = 0; y < height; y++)
                for (int x = 0; x < width; x++)
                    f->data[p][(ptrdiff_t)y * f->linesize[p] + x] = x * 23 + y * 47 + p * 61 + 13;
    }
    return f;
}

int main(void)
{
    int cases = 0;
    static const enum AVPixelFormat pairs[][2] = {
        {AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY8}, {AV_PIX_FMT_RGB24, AV_PIX_FMT_RGB24},
        {AV_PIX_FMT_MONOBLACK, AV_PIX_FMT_GRAY8}, {AV_PIX_FMT_GRAY8, AV_PIX_FMT_MONOWHITE},
        {AV_PIX_FMT_GRAY8, AV_PIX_FMT_MONOBLACK}, {AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRAP},
        {AV_PIX_FMT_GBRAP, AV_PIX_FMT_GBRP}, {AV_PIX_FMT_GBRP10LE, AV_PIX_FMT_GBRAP10LE},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P}, {AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRP},

    };
    for (int i = 0; i < FF_ARRAY_ELEMS(pairs); i++)
        for (int mode = 0; mode < 16; mode++) {
            int w = mode & 4 ? 33 : 17, h = 7;
            int sign = CONFIG_LIBVIVE_SWSCALE_GRAPH ? mode : 0;
            AVFrame *src = picture(pairs[i][0], w, h, sign & 1,
                                   CONFIG_LIBVIVE_SWSCALE_GRAPH ? 7 : 256, CONFIG_LIBVIVE_SWSCALE_GRAPH, 0);
            AVFrame *dst = picture(pairs[i][1], w, h, sign & 2,
                                   CONFIG_LIBVIVE_SWSCALE_GRAPH ? 13 : 256, CONFIG_LIBVIVE_SWSCALE_GRAPH, 1);
            if (CONFIG_LIBVIVE_SWSCALE_GRAPH && pairs[i][0] == AV_PIX_FMT_GBRP && pairs[i][1] == AV_PIX_FMT_GBRP) {
                av_frame_free(&src); av_frame_free(&dst);
                src = shared(w, h, sign & 1, 0); dst = shared(w, h, sign & 2, 1);
            }
            AVBufferRef *held[2][4] = {{0}};
            if (mode & 8)
                for (int p = 0; p < 4; p++) {
                    held[0][p] = src->buf[p]; src->buf[p] = NULL;
                    held[1][p] = dst->buf[p]; dst->buf[p] = NULL;
                }
            SwsContext *ctx = sws_alloc_context();
            if (!ctx) abort();
            ctx->flags = SWS_BICUBIC | (mode & 4 ? SWS_UNSTABLE : 0);
            ctx->threads = 3;
            int rc = sws_scale_frame(ctx, dst, src);
            if (rc < 0) return 1;
            const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(dst->format);
            int planes = av_pix_fmt_count_planes(dst->format), total = 0;
            for (int p = 0; p < planes; p++) {
                int rows = p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, d->log2_chroma_h) : h;
                total += rows * av_image_get_linesize(dst->format, w, p);
            }
            int fields[] = {1100 + i, src->format, dst->format, mode, rc, total};
            fwrite(fields, sizeof(fields), 1, stdout);
            for (int p = 0; p < planes; p++) {
                int rows = p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, d->log2_chroma_h) : h;
                int bytes = av_image_get_linesize(dst->format, w, p);
                for (int y = 0; y < rows; y++) {
                    uint8_t *row = dst->data[p] + (ptrdiff_t)y * dst->linesize[p];
                    /* The pin loses odd chroma rows and copies high-depth RGB
                     * planes with a pixel rather than a byte count. */
                    if (!CONFIG_LIBVIVE_SWSCALE_GRAPH && p < 3 &&
                        (dst->format == AV_PIX_FMT_YUV420P || src->format == AV_PIX_FMT_GBRP10LE))
                        row = src->data[p] + (ptrdiff_t)y * src->linesize[p];
                    if ((dst->format == AV_PIX_FMT_MONOWHITE || dst->format == AV_PIX_FMT_MONOBLACK) && (w & 7))
                        row[bytes - 1] &= 0xff << (8 - (w & 7));
                    fwrite(row, 1, bytes, stdout);
                }
            }
            if (mode & 8)
                for (int p = 0; p < 4; p++) {
                    src->buf[p] = held[0][p]; dst->buf[p] = held[1][p];
                }
            av_frame_free(&src); av_frame_free(&dst); sws_free_context(&ctx);
            cases++;
        }
    fprintf(stderr, "%d protected frame windows\n", cases);
    return 0;
}
