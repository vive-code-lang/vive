/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale_internal.h"

static const enum AVPixelFormat inputs[] = {
    AV_PIX_FMT_PAL8, AV_PIX_FMT_RGB8, AV_PIX_FMT_BGR8, AV_PIX_FMT_RGB4_BYTE,
    AV_PIX_FMT_BGR4_BYTE, AV_PIX_FMT_GRAY8, AV_PIX_FMT_YA8
};
static const enum AVPixelFormat outputs[] = {
    AV_PIX_FMT_RGB24, AV_PIX_FMT_BGR24, AV_PIX_FMT_RGBA, AV_PIX_FMT_BGRA, AV_PIX_FMT_ARGB,
    AV_PIX_FMT_ABGR, AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRAP, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUVA444P16BE
};

static void fill_palette(uint32_t *palette, uint32_t n)
{
    for (int i = 0; i < 256; ++i) {
        n = 1664525U * n + 1013904223U;
        palette[i] = n;
    }
}

static void tables(void)
{
    static SwsInternal c;
    uint32_t palette[256];
    for (unsigned s = 0; s < FF_ARRAY_ELEMS(inputs); ++s) {
        c.opts.src_format = inputs[s];
        for (unsigned d = 0; d < FF_ARRAY_ELEMS(outputs); ++d) {
            c.opts.dst_format = outputs[d];
            for (unsigned trial = 0; trial < 5; ++trial) {
                uint32_t coeff = 654321 * (trial + 1);
                for (int i = 0; i < 9; ++i) {
                    coeff = 1664525U * coeff + 1013904223U;
                    c.input_rgb2yuv_table[i] = trial ? (int16_t)(coeff >> 16) : i % 4 == 0 ? 32768 : 0;
                }
                fill_palette(palette, coeff);
                ff_update_palette(&c, c.opts.src_format == AV_PIX_FMT_PAL8 ? palette : NULL);
                uint32_t tag[] = {s, d, trial};
                fwrite(tag, sizeof(tag), 1, stdout);
                fwrite(c.pal_rgb, sizeof(c.pal_rgb), 1, stdout);
                fwrite(c.pal_yuv, sizeof(c.pal_yuv), 1, stdout);
            }
        }
    }
}

static void exercise(int sf, int df, int mode, int cs)
{
    const int sw = 35, sh = 13, dw = 27, dh = 17;
    AVFrame *src = sws_test_picture(sf, sw, sh, mode == 1 ? 1 : 0, 0);
    AVFrame *dst = sws_test_picture(df, dw, dh, mode == 1 ? 15 : 0, 1);
    if (sf == AV_PIX_FMT_PAL8) {
        src->buf[1] = av_buffer_alloc(AVPALETTE_SIZE);
        if (!src->buf[1]) abort();
        src->data[1] = src->buf[1]->data;
    }
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    ctx->flags = SWS_BICUBIC;
    ctx->threads = 1;
    int ret[2] = {0};
    if (mode != 2) {
        ctx->src_format = sf; ctx->dst_format = df;
        ctx->src_w = sw; ctx->src_h = sh; ctx->dst_w = dw; ctx->dst_h = dh;
        ret[0] = sws_init_context(ctx, NULL, NULL);
        if (ret[0] >= 0) {
            const int *coeff = sws_getCoefficients(cs);
            ret[0] = sws_setColorspaceDetails(ctx, coeff, 1, coeff, 0, 0, 65536, 65536);
        }
    } else {
        if (!(av_pix_fmt_desc_get(df)->flags & AV_PIX_FMT_FLAG_RGB))
            dst->colorspace = cs == SWS_CS_ITU709 ? AVCOL_SPC_BT709 : AVCOL_SPC_SMPTE170M;
    }
    for (int f = 0; f < 2 && ret[0] >= 0; ++f) {
        if (sf == AV_PIX_FMT_PAL8)
            fill_palette((uint32_t *)src->data[1], 458177 + 47 * f);
        const uint8_t *slice[] = {src->data[0], src->data[1], NULL, NULL};
        if (mode == 2) ret[f] = sws_scale_frame(ctx, dst, src);
        else if (mode == 1) {
            ret[f] = sws_scale(ctx, slice, src->linesize, 0, 6, dst->data, dst->linesize);
            if (ret[f] >= 0) {
                slice[0] += 6 * src->linesize[0];
                int n = sws_scale(ctx, slice, src->linesize, 6, sh - 6, dst->data, dst->linesize);
                ret[f] = n < 0 ? n : ret[f] + n;
            }
        } else ret[f] = sws_scale(ctx, slice, src->linesize, 0, sh, dst->data, dst->linesize);
    }
    sws_test_write_frame(dst, ret);
    sws_freeContext(ctx);
    av_frame_free(&src);
    av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!strcmp(argv[1], "--tables")) {
        tables();
        return ferror(stdout);
    }
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    unsigned s, d;
    int mode, matrix;
    while (scanf("%u%u%d%d", &s, &d, &mode, &matrix) == 4) {
        exercise(inputs[s], outputs[d], mode, matrix);
        fflush(stdout);
    }
    return ferror(stdout);
}
