/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

static void resize(enum AVPixelFormat sf, enum AVPixelFormat df, int sw, int sh,
                   int dw, int dh, int flags, int gamma, int dynamic, int split, int reverse)
{
    AVFrame *src = sws_test_picture(sf, sw, sh, reverse ? 5 : 0, 0);
    AVFrame *dst = sws_test_picture(df, dw, dh, reverse ? 10 : 0, 1);
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    ctx->threads = 1;
    ctx->flags = flags;
    ctx->gamma_flag = gamma;
    int ret[2] = {0};
    if (dynamic) {
        ret[0] = sws_scale_frame(ctx, dst, src);
    } else {
        ctx->src_w = sw;
        ctx->src_h = sh;
        ctx->dst_w = dw;
        ctx->dst_h = dh;
        ctx->src_format = sf;
        ctx->dst_format = df;
        if (sws_init_context(ctx, NULL, NULL) < 0) abort();
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(sf);
        for (int i = 0; i < (split ? 2 : 1); i++) {
            const uint8_t *line[4] = {0};
            int y = i ? split : 0, n = i ? sh - split : (split ? split : sh);
            for (int p = 0; p < 4 && src->data[p]; p++) {
                int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
                line[p] = src->data[p] + (ptrdiff_t)(y >> sub) * src->linesize[p];
            }
            ret[i] = sws_scale(ctx, line, src->linesize, y, n, dst->data, dst->linesize);
        }
    }
    sws_test_write_frame(dst, ret);
    sws_freeContext(ctx);
    av_frame_free(&src);
    av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (atoi(argv[1]) == 0) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    char src[64], dst[64];
    int sw, sh, dw, dh, flags, gamma, dynamic, split, reverse;
    while (scanf("%63s%63s%d%d%d%d%d%d%d%d%d", src, dst, &sw, &sh, &dw, &dh, &flags,
                 &gamma, &dynamic, &split, &reverse) == 11) {
        resize(av_get_pix_fmt(src), av_get_pix_fmt(dst), sw, sh, dw, dh,
               flags, gamma, dynamic, split, reverse);
        fflush(stdout);
    }
    return 0;
}
