/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libswscale/swscale_internal.h"

static void emit(int kind, int case_no, int detail, const void *data, size_t size)
{
    uint32_t header[] = {kind, case_no, detail, size};
    fwrite(header, sizeof(header), 1, stdout);
    if (size) fwrite(data, 1, size, stdout);
}

static void ranges(void)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8, AV_PIX_FMT_RGB24,
        AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_MONOBLACK, AV_PIX_FMT_GBRP16LE, AV_PIX_FMT_XYZ12LE,
    };
    static const int depths[] = {0, 8, 9, 10, 12, 14, 15, 16, 19, 31, 32};
    SwsContext *ctx = sws_alloc_context();
    if (!ctx) abort();
    SwsInternal *c = sws_internal(ctx);
    for (size_t f = 0; f < FF_ARRAY_ELEMS(formats); f++)
        for (size_t d = 0; d < FF_ARRAY_ELEMS(depths); d++)
            for (int pair = 0; pair < 4; pair++) {
                c->opts.dst_format = formats[f]; c->dstBpc = depths[d];
                c->opts.src_range = pair >> 1; c->opts.dst_range = pair & 1;
                c->lumConvertRange_coeff = 789; c->chrConvertRange_coeff = 123;
                c->lumConvertRange_offset = -321; c->chrConvertRange_offset = 987;
                ff_sws_init_range_convert(c);
                uint64_t values[] = {c->lumConvertRange != NULL, c->chrConvertRange != NULL,
                    c->lumConvertRange_coeff, c->chrConvertRange_coeff,
                    (uint64_t)c->lumConvertRange_offset, (uint64_t)c->chrConvertRange_offset};
                int identity = (int)(f * FF_ARRAY_ELEMS(depths) + d);
                emit(1, identity, pair, values, sizeof(values));
                if (!c->lumConvertRange || !c->chrConvertRange) continue;
                _Alignas(64) uint32_t planes[3][64];
                for (int p = 0; p < 3; p++)
                    for (int x = 0; x < 64; x++) {
                        unsigned v = (x * 773 + p * 12309 + pair * 123) & 32767;
                        planes[p][x] = c->dstBpc <= 14 ? v | (32767 - v) << 16 : (v << 4) | p;
                    }
                c->lumConvertRange((int16_t *)planes[0], 13, c->lumConvertRange_coeff, c->lumConvertRange_offset);
                c->chrConvertRange((int16_t *)planes[1], (int16_t *)planes[2], 13,
                                   c->chrConvertRange_coeff, c->chrConvertRange_offset);
                emit(2, identity, pair, planes, sizeof(planes));
            }
    sws_free_context(&ctx);
}

static AVFrame *picture(enum AVPixelFormat fmt, int w, int h)
{
    AVFrame *f = av_frame_alloc();
    if (!f) abort();
    f->format = fmt; f->width = w; f->height = h;
    if (av_frame_get_buffer(f, 64) < 0) abort();
    for (int p = 0; p < AV_NUM_DATA_POINTERS && f->buf[p]; p++)
        for (size_t i = 0; i < f->buf[p]->size; i++)
            f->buf[p]->data[i] = (uint8_t)(i * 61 + (i >> 8) * 43 + p * 157);
    return f;
}

static void scale(void)
{
    static const enum AVPixelFormat pairs[][2] = {
        {AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P}, {AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV444P16LE},
        {AV_PIX_FMT_GRAY8,AV_PIX_FMT_RGB24}, {AV_PIX_FMT_RGB24,AV_PIX_FMT_GRAY8},
        {AV_PIX_FMT_MONOBLACK,AV_PIX_FMT_YUV420P}, {AV_PIX_FMT_RGB24,AV_PIX_FMT_MONOWHITE},
        {AV_PIX_FMT_YA8,AV_PIX_FMT_YUV420P}, {AV_PIX_FMT_PAL8,AV_PIX_FMT_NV12},
        {AV_PIX_FMT_RGB24,AV_PIX_FMT_YUV420P}, {AV_PIX_FMT_GBRP10LE,AV_PIX_FMT_YUV444P16LE},
        {AV_PIX_FMT_YUV444P16LE,AV_PIX_FMT_GBRP}, {AV_PIX_FMT_YUV420P10BE,AV_PIX_FMT_GRAY16LE},
        {AV_PIX_FMT_GRAYF32LE,AV_PIX_FMT_YUV444P16LE},
    };
    static const int flags[] = {SWS_FAST_BILINEAR,SWS_BICUBIC,SWS_BILINEAR | SWS_ACCURATE_RND};
    for (size_t pair = 0; pair < FF_ARRAY_ELEMS(pairs); pair++)
        for (size_t mode = 0; mode < FF_ARRAY_ELEMS(flags); mode++) {
            enum AVPixelFormat a = pairs[pair][0], b = pairs[pair][1];
            SwsContext *ctx = sws_getContext(35, 13, a, 29, 17, b, flags[mode], NULL, NULL, NULL);
            int ok = ctx != NULL;
            emit(3, pair, mode, &ok, sizeof(ok));
            if (!ctx) continue;
            SwsInternal *c = sws_internal(ctx);
            int slots[] = {c->srcBpc,c->dstBpc,c->needs_hcscale,c->hyScale != NULL,c->hcScale != NULL,
                c->hyscale_fast != NULL,c->hcscale_fast != NULL,c->xyz12Torgb48 != NULL,c->rgb48Toxyz12 != NULL,
                c->lumToYV12 != NULL,c->chrToYV12 != NULL,c->readLumPlanar != NULL,c->readChrPlanar != NULL,
                c->yuv2plane1 != NULL,c->yuv2planeX != NULL,c->yuv2packed1 != NULL,c->yuv2nv12cX != NULL};
            emit(4, pair, mode, slots, sizeof(slots));
            if (c->hChrFilterSize == c->hLumFilterSize &&
                c->hyScale != c->hcScale) abort();
            if (c->srcBpc == 8 && c->hyScale && c->hLumFilter && c->hLumFilterPos) {
                _Alignas(64) uint8_t samples[512], via_context[512], without_context[512];
                for (int i = 0; i < sizeof(samples); i++) samples[i] = i * 83 + 17;
                memset(via_context, 0xa5, sizeof(via_context)); memcpy(without_context, via_context, sizeof(via_context));
                c->hyScale(c, (int16_t *)via_context, 29, samples, c->hLumFilter, c->hLumFilterPos, c->hLumFilterSize);
                c->hyScale(NULL, (int16_t *)without_context, 29, samples, c->hLumFilter, c->hLumFilterPos, c->hLumFilterSize);
                if (memcmp(via_context, without_context, sizeof(via_context))) abort();
                emit(5, pair, mode, without_context, sizeof(without_context));
            }
            AVFrame *src = picture(a, 35, 13), *dst = picture(b, 29, 17);
            int ret = sws_scale_frame(ctx, dst, src);
            if (ret < 0) abort();
            const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(b);
            for (int p = 0; p < av_pix_fmt_count_planes(b); p++) {
                int h = (p == 1 || p == 2) ? AV_CEIL_RSHIFT(dst->height, d->log2_chroma_h) : dst->height;
                int size = av_image_get_linesize(b, dst->width, p);
                uint32_t header[] = {6, pair, mode * 4 + p, (uint32_t)h * size};
                fwrite(header, sizeof(header), 1, stdout);
                for (int y = 0; y < h; y++)
                    fwrite(dst->data[p] + (ptrdiff_t)y * dst->linesize[p], 1, size, stdout);
            }
            av_frame_free(&src); av_frame_free(&dst); sws_free_context(&ctx);
        }
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (strcmp(argv[1], "native")) {
        unsigned mask = 0;
        if (av_parse_cpu_caps(&mask, argv[1]) < 0) return 2;
        av_force_cpu_flags(av_get_cpu_flags() & mask);
    }
    av_log_set_level(AV_LOG_QUIET);
    ranges(); scale();
    return ferror(stdout);
}
