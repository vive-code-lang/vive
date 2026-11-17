/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

static void scale(enum AVPixelFormat sf, enum AVPixelFormat df, int sw, int sh, int dw, int dh,
                  unsigned flags, int threads)
{
    SwsContext *c = sws_alloc_context();
    if (!c) abort();
    c->src_w = sw; c->src_h = sh; c->src_format = sf;
    c->dst_w = dw; c->dst_h = dh; c->dst_format = df;
    c->flags = flags;
    c->threads = threads;
    if (sws_init_context(c, NULL, NULL) < 0) abort();
    unsigned align = sws_receive_slice_alignment(c);
    unsigned cut = (dh / 2 / align) * align;
    if (!cut) cut = align < dh ? align : dh;
    for (int pass = 0; pass < 3; pass++) {
        AVFrame *src = sws_test_picture(sf, sw, sh, pass == 1 ? 5 : 0, 0);
        AVFrame *dst = sws_test_picture(df, dw, dh, pass == 1 ? 10 : 0, 1);
        int status[7] = {0};
        status[0] = sws_frame_start(c, dst, src);
        if (status[0] >= 0) {
            status[1] = sws_receive_slice(c, 0, cut);
            status[2] = sws_send_slice(c, 0, sh);
            for (int i = 0; i < 2; i++) {
                int second = pass == 0 ? i : !i;
                unsigned begin = second ? cut : 0;
                unsigned count = second ? dh - cut : cut;
                if (count) status[5 + i] = sws_receive_slice(c, begin, count);
            }
            sws_frame_end(c);
        }
        fwrite(status, sizeof(status), 1, stdout);
        sws_test_write_frame(dst, status);
        av_frame_free(&src);
        av_frame_free(&dst);
    }
    sws_freeContext(c);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    const enum AVPixelFormat pairs[][2] = {{AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY8},
        {AV_PIX_FMT_RGB24, AV_PIX_FMT_YUV444P}, {AV_PIX_FMT_YUVA420P10LE, AV_PIX_FMT_RGBA64BE},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P}};
    const enum SwsFlags modes[] = {SWS_FAST_BILINEAR, SWS_BICUBIC, SWS_LANCZOS};
    for (size_t pair = 0; pair < sizeof(pairs)/sizeof(*pairs); pair++)
        for (size_t m = 0; m < sizeof(modes)/sizeof(*modes); m++)
            for (int threads = 1; threads <= 3; threads += 2)
                scale(pairs[pair][0], pairs[pair][1], 27, 41, 39, 64, modes[m], threads);
    return ferror(stdout) != 0;
}
