/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"
#include "libswscale/rgb2rgb.h"

enum { WIDTH = 2, HEIGHT = 4, PITCH = 64, FILL = 0xcb };

static struct SwsContext *legacy(void)
{
    return sws_getContext(WIDTH, HEIGHT, AV_PIX_FMT_YUV410P,
                          WIDTH, HEIGHT, AV_PIX_FMT_YUV420P, SWS_POINT, NULL, NULL, NULL);
}

static int tight(int descending, int alias)
{
    const long page = sysconf(_SC_PAGESIZE);
    uint8_t *guard = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (guard == MAP_FAILED || mprotect(guard + page, page, PROT_NONE)) return 1;
    uint8_t y[HEIGHT][8] = {{0}}, luma[HEIGHT][8] = {{0}}, u[16] = {31}, v[16] = {75}, other[16] = {0};
    uint8_t *pair = guard + page - 2;
    memset(pair - 1, FILL, 3);
    if (alias) pair[descending] = u[0];
    const uint8_t *src[] = { y[0], alias ? pair + descending : u, v, NULL };
    uint8_t *dst[] = { luma[0], pair + descending, other, NULL };
    int ss[] = {8, 16, 16, 0}, ds[] = {8, descending ? -1 : 1, 1, 0};
    struct SwsContext *ctx = legacy();
    if (!ctx || sws_scale(ctx, src, ss, 0, HEIGHT, dst, ds) != HEIGHT) return 1;
    int valid = pair[-1] == FILL && pair[0] == u[0] && pair[1] == u[0] &&
                other[0] == v[0] && other[1] == v[0];
    sws_freeContext(ctx);
    munmap(guard, 2 * page);
    return valid ? 0 : 2;
}

/* A complete sixteen-sample group may occupy precisely the end of a plane. */
static int lane_edge(int alias)
{
    long page = sysconf(_SC_PAGESIZE);
    uint8_t *mem = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED || mprotect(mem + page, page, PROT_NONE)) return 1;
    uint8_t b[32], separate[32], *a = mem + page - 16;
    uint8_t *out = alias ? a - 16 : separate;
    for (int x = 0; x < 16; x++) { a[x] = 25 + x; b[x] = 99 - x; }
    ff_sws_rgb2rgb_init();
    interleaveBytes(a, b, out, 16, 1, 16, 16, 32);
    for (int x = 0; x < 16; x++)
        if (out[2*x] != 25+x || out[2*x+1] != 99-x) return 2;
    munmap(mem, 2 * page);
    return 0;
}

static int padding(int mode)
{
    AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
    struct SwsContext *ctx = mode == 2 ? sws_alloc_context() : legacy();
    if (!src || !dst || !ctx) return 1;
    if (mode == 2) ctx->flags = SWS_POINT;
    src->width = dst->width = WIDTH;
    src->height = dst->height = HEIGHT;
    src->format = AV_PIX_FMT_YUV410P;
    dst->format = AV_PIX_FMT_YUV420P;
    if (av_frame_get_buffer(src, PITCH) < 0 || av_frame_get_buffer(dst, PITCH) < 0) return 1;
    memset(src->data[0], 12, HEIGHT * src->linesize[0]);
    for (int p = 1; p <= 2; p++) {
        src->data[p][0] = 31 * p;
        memset(dst->data[p], FILL, 2 * dst->linesize[p]);
    }
    int ret = mode ? sws_scale_frame(ctx, dst, src) :
        sws_scale(ctx, (const uint8_t *const *)src->data, src->linesize, 0, HEIGHT,
                  dst->data, dst->linesize);
    if (ret < 0) return 1;
    for (int p = 1; p <= 2; p++)
        for (int i = 0; i < 2; i++)
            if (fwrite(dst->data[p] + i * dst->linesize[p], PITCH, 1, stdout) != 1) return 1;
    sws_freeContext(ctx);
    av_frame_free(&src);
    av_frame_free(&dst);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    if (!strcmp(argv[2], "guard-lane")) return lane_edge(0);
    if (!strcmp(argv[2], "guard-lane-alias")) return lane_edge(1);
    if (!strcmp(argv[2], "guard")) return tight(0, 0);
    if (!strcmp(argv[2], "guard-reverse")) return tight(1, 0);
    if (!strcmp(argv[2], "guard-alias")) return tight(1, 1);
    if (!strcmp(argv[2], "raw")) return padding(0);
    if (!strcmp(argv[2], "legacy")) return padding(1);
    if (!strcmp(argv[2], "graph")) return padding(2);
    return 1;
}
