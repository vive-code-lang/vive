/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare raw guarded planes with independently padded stock, or compare
 * complete refcounted allocations through the two public frame APIs. */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libswscale/swscale.h"

typedef struct Plane { uint8_t *start; size_t size; int width, rows; } Plane;

static void unmap_plane(void *opaque, uint8_t *data)
{
    size_t size = (uintptr_t)opaque, page = sysconf(_SC_PAGESIZE);
    munmap(data - page, size + 2 * page);
}

static Plane plane(AVFrame *f, int n, int rows, int reverse, int tight, int bgr, int src)
{
    int width = av_image_get_linesize(f->format, f->width, n);
    size_t stride = FFALIGN(width + 256, 64), page = sysconf(_SC_PAGESIZE);
    size_t size = FFALIGN((3 * rows + 2) * stride, page);
    uint8_t *map = mmap(NULL, size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (map == MAP_FAILED || mprotect(map + page, size, PROT_READ | PROT_WRITE)) abort();
    uint8_t *base = map + page, *low = base + (rows + 1) * stride;
    if (tight) low = bgr && reverse ? base : base + size - ((rows - 1) * stride + width);
    if (tight && n == 2) low = reverse ? base + size - ((rows - 1) * stride + width) : base;
    f->data[n] = low + (reverse ? (rows - 1) * stride : 0);
    f->linesize[n] = reverse ? -(int)stride : (int)stride;
    f->buf[n] = av_buffer_create(base, size, unmap_plane, (void *)(uintptr_t)size, 0);
    if (!f->buf[n]) abort();
    memset(base, src ? 0x73 : 0xd9, size);
    if (src)
        for (int r = 0; r < rows; ++r)
            for (int x = 0; x < width; ++x)
                f->data[n][(ptrdiff_t)r * f->linesize[n] + x] = x * 71 + r * 53 + (x >> 2) * r;
    return (Plane){base, size, width, rows};
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    int bgr = !strcmp(argv[1], "bgr"), raw = !strcmp(argv[2], "raw");
    int reference = !strcmp(argv[2], "reference"), graph = !strncmp(argv[2], "graph", 5);
    int half = bgr || strstr(argv[1], "420") != NULL;
    int yuyv = !strncmp(argv[1], "yuyv", 4);
    int w = atoi(argv[3]), h = atoi(argv[4]), signs = atoi(argv[5]);
    AVFrame *in = av_frame_alloc(), *out = av_frame_alloc();
    in->width = out->width = w;
    in->height = out->height = h;
    in->format = bgr ? AV_PIX_FMT_BGR24 : yuyv ? AV_PIX_FMT_YUYV422 : AV_PIX_FMT_UYVY422;
    out->format = half ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUV422P;
    Plane s = plane(in, 0, h, signs & 1, raw, bgr, 1), target[3];
    for (int p = 0; p < 3; ++p)
        target[p] = plane(out, p, half && p ? (h + 1) / 2 : h, (signs & 2) ^ (p == 2 && (signs & 4) ? 2 : 0), raw, bgr, 0);
    if (reference && bgr)
        memcpy(in->data[0] + (ptrdiff_t)h * in->linesize[0],
               in->data[0] + (ptrdiff_t)(h - 1) * in->linesize[0], s.width);
    struct SwsContext *ctx = graph ? sws_alloc_context() :
        sws_getContext(w, h, in->format, w, h, out->format, SWS_BICUBIC, NULL, NULL, NULL);
    if (!ctx) return 3;
    if (graph) ctx->threads = !strcmp(argv[2], "graph1") ? 1 : 4;
    int n = raw || reference ? sws_scale(ctx, (const uint8_t *const *)in->data, in->linesize,
                                        0, h, out->data, out->linesize) : sws_scale_frame(ctx, out, in);
    if (n < 0) return 4;
    fwrite(&n, sizeof(n), 1, stdout);
    for (int p = 0; p < 3; p++) {
        if (raw || reference) {
            for (int r = 0; r < target[p].rows; r++)
                fwrite(out->data[p] + (ptrdiff_t)r * out->linesize[p], 1, target[p].width, stdout);
        } else {
            fwrite(target[p].start, 1, target[p].size, stdout);
        }
    }
    av_frame_free(&out);
    av_frame_free(&in);
    sws_freeContext(ctx);
    return 0;
}
