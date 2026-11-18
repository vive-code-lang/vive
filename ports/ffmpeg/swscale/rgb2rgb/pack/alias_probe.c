/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* All planes may point into the same allocation. Compare the entire arena,
 * including earlier rows that can serve as input to later groups. */
#include "config.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/log.h"
#include "libswscale/rgb2rgb.h"
#include "libswscale/swscale.h"

/* A 16-pixel AltiVec tail reads at aligned addresses. Stage one complete
 * group for the independent stock reference; a raw plane exposes its visible
 * rows and the gaps between them. Direct access remains valid inside them. */
static uint8_t *tail_row(const AVFrame *f, int p, int start, int row, int rows, int width, int native_pitch, int reverse, int align)
{
    int pitch = f->linesize[p];
    uint8_t *base = f->data[p] + (ptrdiff_t)(start + (reverse ? rows - 1 : 0)) * pitch;
    if (reverse) { pitch = -pitch; native_pitch = -native_pitch; }
    ptrdiff_t end = (ptrdiff_t)(rows - 1) * pitch;
    ptrdiff_t lo = FFMIN(end, 0), hi = FFMAX(end, 0) + width;
    ptrdiff_t pos = (ptrdiff_t)row * native_pitch;
    if (pos < lo || pos + width > hi)
        pos = (ptrdiff_t)row * pitch;
    if (!align) return base + pos;
    ptrdiff_t aligned = pos - (((uintptr_t)base + pos) & 15);
    return base + (aligned >= lo && aligned + width <= hi ? aligned : pos);
}

static int tail_reference(const AVFrame *src, AVFrame *dst, int start, int h, int reverse)
{
    _Alignas(16) uint8_t planes[3][32], packed[32];
    const uint8_t *in[] = {planes[0], planes[1], planes[2], NULL};
    uint8_t *out[] = {packed, NULL, NULL, NULL};
    int ss[] = {32, 32, 32, 0}, ds[] = {32, 0, 0, 0};
    int vector = !!(av_get_cpu_flags() & AV_CPU_FLAG_ALTIVEC);
    int group = vector ? 16 : HAVE_FAST_64BIT ? 4 : 2;
    SwsContext *ctx = sws_getContext(group, 1, src->format, group, 1, dst->format, SWS_POINT, NULL, NULL, NULL);
    if (!ctx) abort();
    for (int r = 0; r < h; ++r) {
        uint8_t *row[3], *target = tail_row(dst, 0, start, r, h, 32, dst->linesize[0], reverse, vector);
        row[0] = tail_row(src, 0, start, r, h, 16, src->linesize[0], reverse, vector);
        for (int p = 1; p <= 2; ++p)
            row[p] = tail_row(src, p, start / 2, r / 2, (h + 1) / 2, 8, src->linesize[1], reverse, vector);
        for (int x = 0; x < 16; x += group) {
            memcpy(planes[0], row[0] + x, group);
            memcpy(planes[1], row[1] + x / 2, group / 2);
            memcpy(planes[2], row[2] + x / 2, group / 2);
            if (sws_scale(ctx, in, ss, 0, 1, out, ds) != 1) abort();
            memcpy(target + 2 * x, packed, 2 * group);
        }
    }
    sws_freeContext(ctx);
    return h;
}

static void one(int api, int vertical, int uyvy, int w, int h, int layout, int signs, int slice, int tight)
{
    int cs = tight ? (w + 1) / 2 : 96;
    int ys = tight ? w : 144;
    int ds = tight ? ((4 * ((w + 1) / 2) + 7) & ~7) : 192;
    const int ranges[][3] = {
        {-2100, -1600, -1000}, {-3, -1600, -1000}, {3, -1600, -1000},
        {-2100, -1, -1000}, {-2100, -1600, 1}, {-3, 1, 2}, {8, -8, 16},
        {ds + 2, -ds + 5, 1}, {-ds - 7, ds + 1, cs - 2}, {3, 3, 3}
    };
    int offsets[3], ds_phase = 0, vs = cs;
    memcpy(offsets, ranges[layout < 10 ? layout : 0], sizeof(offsets));
    if (layout >= 10) {
        int phase = (layout - 10) & 15, overlap = (layout - 10) >> 4;
        ys = w + phase;
        cs = (w + 1) / 2 + ((phase * 3) & 15);
        vs = (w + 1) / 2 + ((phase * 5 + 1) & 15);
        ds = 2 * w + ((phase + 7) & 15);
        ds_phase = (phase * 3) & 15;
        offsets[0] = (overlap == 1 ? -19 : -1100) + phase;
        offsets[1] = (overlap == 2 ? -7 : -650) + ((phase * 3 + 1) & 15);
        offsets[2] = (overlap == 2 ? 11 : -310) + ((phase * 7 + 2) & 15);
    }
    const int center = 4096, size = 8192;
    AVBufferRef *arena = av_buffer_alloc(size);
    AVFrame *src = av_frame_alloc(), *dst = av_frame_alloc();
    if (!arena || !src || !dst) abort();
    for (int i = 0; i < size; i++) arena->data[i] = (i * 79 + (i >> 4) * 151 + (i >> 8) * 83 + layout * 21) & 255;
    src->format = vertical == 2 ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUV422P;
    dst->format = uyvy ? AV_PIX_FMT_UYVY422 : AV_PIX_FMT_YUYV422;
    src->width = dst->width = w;
    src->height = dst->height = h;
    src->buf[0] = av_buffer_ref(arena);
    dst->buf[0] = av_buffer_ref(arena);
    for (int i = 0; i < 3; i++) {
        src->data[i] = arena->data + center + offsets[i];
        src->linesize[i] = ((signs >> i) & 1 ? -1 : 1) * (i == 2 ? vs : i == 1 ? cs : ys);
    }
    dst->data[0] = arena->data + center + ds_phase;
    dst->linesize[0] = signs & 8 ? -ds : ds;
    int result[2] = {0};
    if (api == 4 && !ARCH_PPC) api = 1;
    if (api == 4) {
        for (int i = 0; i < (slice ? 2 : 1); ++i) {
            int start = slice && (slice < 0 ? !i : i) ? 2 : 0;
            int rows = !slice ? h : start ? h - 2 : 2;
            result[i] = tail_reference(src, dst, start, rows, slice < 0);
        }
    } else if (api == 0) {
        void (*writer)(const uint8_t *, const uint8_t *, const uint8_t *, uint8_t *,int,int,int,int,int);
        if (vertical == 2) writer = uyvy ? yv12touyvy : yv12toyuy2;
        else writer = uyvy ? yuv422ptouyvy : yuv422ptoyuy2;
        writer(src->data[0], src->data[1], src->data[2], dst->data[0], w, h,
               src->linesize[0], src->linesize[1], dst->linesize[0]);
    } else {
        SwsContext *ctx = api == 3 ? sws_alloc_context() :
            sws_getContext(w, h, src->format, w, h, dst->format, SWS_POINT, NULL, NULL, NULL);
        if (!ctx) abort();
        if (api >= 2) {
            ctx->flags = SWS_POINT;
            result[0] = sws_scale_frame(ctx, dst, src);
        } else {
            for (int j = 0; j < (slice ? 2 : 1); j++) {
                int half = slice < 0 ? 1 - j : j;
                int start = slice && half ? 2 : 0;
                int rows = slice && !half ? 2 : h - start;
                const uint8_t *part[4] = {src->data[0] + start * src->linesize[0],
                    src->data[1] + start / vertical * src->linesize[1],
                    src->data[2] + start / vertical * src->linesize[2], NULL};
                result[j] = sws_scale(ctx, part, src->linesize, start, rows, dst->data, dst->linesize);
            }
        }
        sws_freeContext(ctx);
    }
    if (result[0] < 0 || result[1] < 0 || dst->data[0] != arena->data + center + ds_phase) abort();
    uint64_t extent = sizeof result + size;
    fwrite(&extent, sizeof extent, 1, stdout);
    fwrite(result, sizeof result, 1, stdout);
    fwrite(arena->data, size, 1, stdout);
    av_frame_free(&src);
    av_frame_free(&dst);
    av_buffer_unref(&arena);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    ff_sws_rgb2rgb_init();
    int api, v, order, w, h, layout, signs, slice, tight;
    while (scanf("%d%d%d%d%d%d%d%d%d", &api, &v, &order, &w, &h, &layout, &signs, &slice, &tight) == 9) {
        one(api, v, order, w, h, layout, signs, slice, tight);
        fflush(stdout);
    }
    return ferror(stdout);
}
