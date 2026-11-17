/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

static void convert(enum AVPixelFormat sf, enum AVPixelFormat df, int w, int h, int mode,
                    int si, int di, int split, int bottom, int dynamic, int alias)
{
    AVFrame *src = sws_test_picture(sf, w, h, si, 0), *dst = sws_test_picture(df, w, h, di, 1);
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    ctx->flags = SWS_POINT;
    ctx->threads = 1;
    ctx->alpha_blend = mode;
    if (alias) {
        av_buffer_unref(&dst->buf[0]);
        dst->buf[0] = av_buffer_ref(src->buf[0]);
        dst->data[0] = src->data[0] + (alias == 1 ? 0 : alias == 2 ? 4 : -4);
        dst->linesize[0] = src->linesize[0];
    }
    int ret[2] = {0}, slices = split ? 2 : 1;
    if (dynamic) {
        ret[0] = sws_scale_frame(ctx, dst, src);
    } else {
        ctx->src_w = ctx->dst_w = w;
        ctx->src_h = ctx->dst_h = h;
        ctx->src_format = sf;
        ctx->dst_format = df;
        if (sws_init_context(ctx, NULL, NULL) < 0) abort();
        const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(sf);
        for (int i = 0; i < slices; i++) {
            int second = split && (bottom ? !i : i);
            int y = second ? split : 0;
            int rows = second ? h - split : (split ? split : h);
            const uint8_t *lines[4] = {0};
            for (int p = 0; p < 4 && src->data[p]; p++) {
                int ch = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
                lines[p] = src->data[p] + (y >> ch) * (ptrdiff_t)src->linesize[p];
            }
            ret[i] = sws_scale(ctx, lines, src->linesize, y, rows, dst->data, dst->linesize);
        }
    }
    sws_test_write_frame(dst, ret);
    sws_freeContext(ctx);
    av_frame_free(&dst);
    av_frame_free(&src);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    char sf[64], df[64];
    int w, h, mode, si, di, split, bottom, dynamic, alias;
    while (scanf("%63s%63s%d%d%d%d%d%d%d%d%d", sf, df, &w, &h, &mode, &si, &di,
                 &split, &bottom, &dynamic, &alias) == 11) {
        convert(av_get_pix_fmt(sf), av_get_pix_fmt(df), w, h, mode, si, di, split, bottom, dynamic, alias);
        fflush(stdout);
    }
    return 0;
}
