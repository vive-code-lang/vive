/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include "../test_guard.h"
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

static int guard_output(int chroma)
{
    int w = chroma ? 8 : 3, h = chroma ? 8 : 2;
    enum AVPixelFormat dest = chroma ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_RGB24;
    SwsContext *ctx = sws_getContext(w, h, AV_PIX_FMT_BAYER_BGGR8, w, h, dest,
                                     SWS_POINT, NULL, NULL, NULL);
    if (!ctx) return 2;
    uint8_t input[256] = {0}, y[128] = {0}, u[128] = {0};
    const uint8_t *src[4] = {input};
    int ss[4] = {16}, ds[4] = {chroma ? 8 : 9, 16, 4};
    uint8_t *output = sws_test_guarded_end(chroma ? 16 : 18);
    uint8_t *dst[4] = {chroma ? y : output, chroma ? u : NULL, chroma ? output : NULL};
    memset(output, 0xd9, chroma ? 16 : 18);
    if (sws_scale(ctx, src, ss, 0, h, dst, ds) != h) return 3;
    for (int i = 0; i < (chroma ? 16 : 18); i++)
        if (output[i] != (chroma ? 128 : 0)) return 4;
    sws_freeContext(ctx);
    return 0;
}

static int shared_pixels(enum AVPixelFormat sf, enum AVPixelFormat df, int offset, int reverse)
{
    const int w = 10, h = 8, pitch = 80;
    uint8_t shared[8 * 80 + 128], u[64], v[64];
    for (size_t i = 0; i < sizeof(shared); i++) shared[i] = i * 137 + (i >> 3) * 3 + 11;
    memset(u, 0xc3, sizeof(u));
    memset(v, 0xa1, sizeof(v));
    uint8_t *data = shared + 32 + (reverse ? (h - 1) * pitch : 0);
    const uint8_t *src[4] = {data};
    uint8_t *dst[4] = {data + offset, u + (reverse ? 24 : 0), v + (reverse ? 24 : 0)};
    int ss[4] = {reverse ? -pitch : pitch};
    int ds[4] = {ss[0], reverse ? -8 : 8, reverse ? -8 : 8};
    SwsContext *ctx = sws_getContext(w, h, sf, w, h, df, SWS_POINT, NULL, NULL, NULL);
    if (!ctx || sws_scale(ctx, src, ss, 0, h, dst, ds) != h) return 3;
    fwrite(shared, sizeof(shared), 1, stdout);
    fwrite(u, sizeof(u), 1, stdout);
    fwrite(v, sizeof(v), 1, stdout);
    sws_freeContext(ctx);
    return 0;
}

static void convert(enum AVPixelFormat sf, enum AVPixelFormat df, int w, int h, int si, int di,
                    int layout, int split, int bottom, int dynamic, int matrix)
{
    AVFrame *src = sws_test_picture(sf, w, h, si, 0);
    AVFrame *dst = sws_test_picture_layout(df, w, h, di, 1, layout);
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    ctx->threads = 1;
    ctx->flags = SWS_POINT;
    if (matrix && df == AV_PIX_FMT_YUV420P) dst->colorspace = matrix;
    int ret[2] = {0};
    if (dynamic) {
        ret[0] = sws_scale_frame(ctx, dst, src);
    } else {
        ctx->src_w = ctx->dst_w = w;
        ctx->src_h = ctx->dst_h = h;
        ctx->src_format = sf;
        ctx->dst_format = df;
        if (sws_init_context(ctx, NULL, NULL) < 0) abort();
        if (matrix && df == AV_PIX_FMT_YUV420P) {
            const int *coeffs = sws_getCoefficients(matrix);
            if (sws_setColorspaceDetails(ctx, coeffs, 0, coeffs, 0, 0, 65536, 65536) < 0) abort();
        }
        for (int i = 0; i < (split ? 2 : 1); i++) {
            int second = split && (bottom ? !i : i);
            int y = second ? split : 0, n = second ? h - split : (split ? split : h);
            const uint8_t *s[4] = {src->data[0] + (ptrdiff_t)y * src->linesize[0]};
            ret[i] = sws_scale(ctx, s, src->linesize, y, n, dst->data, dst->linesize);
        }
    }
    sws_test_write_frame(dst, ret);
    sws_freeContext(ctx);
    av_frame_free(&src);
    av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc == 6 && !strcmp(argv[1], "alias"))
        return shared_pixels(av_get_pix_fmt(argv[2]), av_get_pix_fmt(argv[3]), atoi(argv[4]), atoi(argv[5]));
    if (argc != 2) return 1;
    av_log_set_level(AV_LOG_ERROR);
    if (!strcmp(argv[1], "guard-rgb") || !strcmp(argv[1], "guard-chroma")) {
        av_force_cpu_flags(0);
        return guard_output(!strcmp(argv[1], "guard-chroma"));
    }
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    char src[64], dst[64];
    int w, h, si, di, layout, split, bottom, dynamic, matrix;
    while (scanf("%63s%63s%d%d%d%d%d%d%d%d%d", src, dst, &w, &h, &si, &di,
                 &layout, &split, &bottom, &dynamic, &matrix) == 11) {
        convert(av_get_pix_fmt(src), av_get_pix_fmt(dst), w, h, si, di, layout, split, bottom, dynamic, matrix);
        fflush(stdout);
    }
    return 0;
}
