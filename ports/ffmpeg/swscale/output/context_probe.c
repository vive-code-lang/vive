/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale.h"

static void exercise(enum AVPixelFormat sf, enum AVPixelFormat df, int flags,
                     int dither, int matrix, int frame_api, int reverse, int threads)
{
    const int sw = 35, sh = 11, dw = 23, dh = threads > 1 ? 73 : 17;
    AVFrame *src = sws_test_picture(sf, sw, sh, reverse ? 5 : 0, 0);
    AVFrame *dst = sws_test_picture(df, dw, dh, reverse ? 10 : 0, 1);
    SwsContext *c = sws_alloc_context();
    if (!c) abort();
    c->threads = threads;
    c->flags = flags;
    c->dither = dither;
    const AVPixFmtDescriptor *sdesc = av_pix_fmt_desc_get(sf), *ddesc = av_pix_fmt_desc_get(df);
    enum AVColorSpace space = matrix == SWS_CS_ITU709 ? AVCOL_SPC_BT709 : AVCOL_SPC_SMPTE170M;
    if (!(sdesc->flags & AV_PIX_FMT_FLAG_RGB)) src->colorspace = space;
    if (!(ddesc->flags & AV_PIX_FMT_FLAG_RGB)) dst->colorspace = space;
    int result[2] = {0};
    if (!frame_api) {
        c->src_w = sw; c->src_h = sh; c->src_format = sf;
        c->dst_w = dw; c->dst_h = dh; c->dst_format = df;
        result[0] = sws_init_context(c, NULL, NULL);
        if (result[0] >= 0) {
            const int *coeff = sws_getCoefficients(matrix);
            result[0] = sws_setColorspaceDetails(c, coeff, src->color_range == AVCOL_RANGE_JPEG,
                                                 coeff, dst->color_range == AVCOL_RANGE_JPEG,
                                                 128, 64000, 68000);
        }
    }
    if (!frame_api && result[0] >= 0) result[0] = sws_frame_start(c, dst, src);
    if (result[0] >= 0) {
        for (int frame = 0; frame < 2; frame++) {
            if (frame) src->data[0][0] ^= 0x57;
            result[frame] = frame_api ? sws_scale_frame(c, dst, src) :
                sws_scale(c, (const uint8_t *const *)src->data, src->linesize, 0, sh, dst->data, dst->linesize);
            if (result[frame] < 0) break;
        }
    }
    sws_test_write_frame(dst, result);
    if (!frame_api) sws_frame_end(c);
    sws_freeContext(c);
    av_frame_free(&src);
    av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    char s[64], d[64];
    int flags, dither, matrix, dynamic, reverse, threads;
    while (scanf("%63s %63s%d%d%d%d%d%d", s, d, &flags, &dither, &matrix, &dynamic, &reverse, &threads) == 8) {
        exercise(av_get_pix_fmt(s), av_get_pix_fmt(d), flags, dither, matrix, dynamic, reverse, threads);
        fflush(stdout);
    }
    return ferror(stdout);
}
