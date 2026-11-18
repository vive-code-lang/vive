/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libswscale/swscale.h"
#include "../test_guard.h"

static void keep(void *unused, uint8_t *data) {}

static uint8_t *plane(AVFrame *frame, int plane_no, int rows, int width, int reverse,
                      int extension, int original, int source)
{
    int extra = original ? width : extension, size = rows * width + extra;
    uint8_t *base = sws_test_guarded(size, reverse);
    if (!base) abort();
    memset(base, source ? 0 : 0xb5, size);
    uint8_t *start = base + (reverse ? extra + (rows - 1) * width : 0);
    int stride = reverse ? -width : width;
    frame->data[plane_no] = start;
    frame->linesize[plane_no] = stride;
    frame->buf[plane_no] = av_buffer_create(base,size,keep,NULL,0);
    if (!frame->buf[plane_no]) abort();
    if (source) {
        for (int y = 0; y < rows; y++)
            for (int x = 0; x < width; x++)
                start[y * stride + x] = (x * 37 + y * 83 + (x * x >> 3)) & 255;
        for (int j = 0; j < extension; j++) {
            int x = reverse ? width - extension + j : j;
            start[rows * stride + x] = (x * 73 + 47) & 255;
        }
    }
    return start;
}

int main(int argc, char **argv)
{
    if (argc != 7) return 1;
    int cpu = atoi(argv[1]), padded = atoi(argv[2]), signs = atoi(argv[3]);
    int w = atoi(argv[4]), src_extra = atoi(argv[5]), y_extra = atoi(argv[6]), h = 3;
    if (!cpu) av_force_cpu_flags(0);
    AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
    src->width = dst->width = w; src->height = dst->height = h;
    src->format = AV_PIX_FMT_BGR24; dst->format = AV_PIX_FMT_YUV420P;
    plane(dst,0,h,w,signs & 2,y_extra,padded,0);
    for (int p = 1; p <= 2; p++)
        plane(dst,p,(h+1)/2,(w+1)/2,0,0,0,0);
    plane(src,0,h,3*w,signs & 1,src_extra,padded,1);
    struct SwsContext *ctx = sws_getContext(w,h,src->format,w,h,dst->format,SWS_BICUBIC,NULL,NULL,NULL);
    if (!ctx || sws_scale_frame(ctx,dst,src) < 0) return 2;
    for (int p = 0; p < 3; p++) {
        int width = p ? (w+1)/2 : w, rows = p ? (h+1)/2 : h;
        for (int row = 0; row < rows; row++)
            if (fwrite(dst->data[p] + row * dst->linesize[p],width,1,stdout) != 1) return 1;
    }
    if (y_extra) {
        int offset = signs & 2 ? w - y_extra : 0;
        if (fwrite(dst->data[0] + (h*dst->linesize[0] + offset),y_extra,1,stdout) != 1) return 1;
    }
    sws_freeContext(ctx);
    av_frame_free(&src); av_frame_free(&dst);
    return 0;
}
