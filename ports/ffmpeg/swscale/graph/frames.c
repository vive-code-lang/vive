/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include <stdint.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavutil/hdr_dynamic_metadata.h"
#include "libavutil/mem.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

static int palette(enum AVPixelFormat fmt, int p)
{
    return p == 1 && (av_pix_fmt_desc_get(fmt)->flags & AV_PIX_FMT_FLAG_PAL);
}

static int plane_count(enum AVPixelFormat fmt)
{
    return av_pix_fmt_desc_get(fmt)->flags & AV_PIX_FMT_FLAG_PAL ? 2 : av_pix_fmt_count_planes(fmt);
}

static int row_bytes(enum AVPixelFormat fmt, int w, int p)
{
    return palette(fmt, p) ? AVPALETTE_SIZE : av_image_get_linesize(fmt, w, p);
}

static int plane_rows(enum AVPixelFormat fmt, int h, int p)
{
    if (palette(fmt, p)) return 1;
    return p == 1 || p == 2 ? AV_CEIL_RSHIFT(h, av_pix_fmt_desc_get(fmt)->log2_chroma_h) : h;
}

static AVFrame *picture(enum AVPixelFormat fmt, int w, int h, int storage,
                        int sign, int extra, int output)
{
    AVFrame *f = av_frame_alloc();
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(fmt);
    if (!f) abort();
    f->format = fmt; f->width = w; f->height = h;
    f->colorspace = d->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
    f->color_range = d->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    f->color_trc = AVCOL_TRC_BT709;
    f->color_primaries = AVCOL_PRI_BT709;
    f->chroma_location = AVCHROMA_LOC_LEFT;
    if (!storage) return f;
    for (int p = 0; p < plane_count(fmt); p++) {
        int rows = plane_rows(fmt, h, p);
        int stride = row_bytes(fmt, w, p) + (palette(fmt, p) ? 0 : extra * (p + 1));
        f->buf[p] = av_buffer_alloc(128 + (size_t)rows * stride);
        if (!f->buf[p]) abort();
        for (size_t j = 0; j < f->buf[p]->size; j++)
            f->buf[p]->data[j] = output ? 0xa5 : (j * 127 + (j >> 2) * 13 + p * 11 + fmt) & 255;
        f->data[p] = f->buf[p]->data + 64;
        f->linesize[p] = palette(fmt, p) ? 0 : stride;
        if ((sign & (1 << p)) && !palette(fmt, p)) {
            f->data[p] += (rows - 1) * stride;
            f->linesize[p] = -stride;
        }
        if (!output) {
            for (int y = 0; y < rows; y++) {
                uint8_t *row = f->data[p] + (ptrdiff_t)y * f->linesize[p];
                for (int x = 0; x < stride; x++)
                    row[x] = 51 * y + 73 * x + (x >> 2) * 3 + p * 17 + fmt;
            }
        }
    }
    return f;
}

static void word(int value) { fwrite(&value, sizeof(value), 1, stdout); }

static int copy_backend;
static void observe(void *ctx, int level, const char *fmt, va_list args)
{
    if (strstr(fmt, "Compiled using backend")) {
        char message[256];
        vsnprintf(message, sizeof(message), fmt, args);
        if (strstr(message, "backend 'memcpy'")) copy_backend++;
    }
}

static void exercise(SwsContext *ctx, const char *sf, const char *df, int w, int h, int dw, int dh,
                     int storage, int si, int di, int sp, int dp, int fields, int loc, int profile, int attempt)
{
    if (profile == 4 && attempt) w += 2;
    int bound = storage == 1 || storage == 3;
    if (profile == 6 || profile == 7) {
#if CONFIG_LIBVIVE_SWSCALE_GRAPH
        dp = profile == 6 ? (attempt == 1 ? 256 : 0) : (attempt ? 0 : 256);
#else
        dp = 256;
        if (profile == 7 && attempt == 1) bound = 0;
#endif
    }
    AVFrame *src = picture(av_get_pix_fmt(sf), w, h, 1, si, sp, 0);
    AVFrame *dst = picture(av_get_pix_fmt(df), dw, dh, bound, di, dp, 1);
    src->chroma_location = dst->chroma_location = loc;
    if (fields) src->flags = dst->flags = AV_FRAME_FLAG_INTERLACED | (fields == 2 ? AV_FRAME_FLAG_TOP_FIELD_FIRST : 0);
    if (profile == 1 || profile == 2) src->color_primaries = AVCOL_PRI_BT2020;
    if (profile == 2) {
        src->color_trc = AVCOL_TRC_SMPTE2084;
        AVDynamicHDRPlus *hdr = av_dynamic_hdr_plus_create_side_data(src);
        if (!hdr) abort();
        hdr->num_windows = 1;
        for (int c = 0; c < 3; c++)
            hdr->params[0].maxscl[c] = (AVRational){attempt ? 14 : 8, 100};
        hdr->params[0].average_maxrgb = (AVRational){attempt ? 3 : 1, 100};
    }
    if ((profile == 3 || profile == 5) && attempt == 1) ctx->threads = 2;
    if (storage == 2) {
        av_frame_unref(dst);
        if (av_frame_ref(dst, src) < 0) abort();
    }
    if ((profile == 5 || profile == 7 || profile == 9) && attempt == 1) av_max_alloc(1);
    int ret = sws_scale_frame(ctx, dst, src);
    if ((profile == 5 || profile == 7 || profile == 9) && attempt == 1) av_max_alloc(INT_MAX);
    int whole = storage && src->format == dst->format && w == dw && h == dh;
#if !CONFIG_LIBVIVE_SWSCALE_GRAPH
    /* A stock no-op copies floor(h/2) chroma rows per slice. If one ends
     * mid-subsampling group, compare that plane to libavutil's plane copy. */
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(dst->format);
    if (ret >= 0 && whole && storage != 2 && desc->log2_chroma_h) {
        int grain = (dh + ctx->threads - 1) / ctx->threads;
        int mask = (1 << desc->log2_chroma_h) - 1;
        if ((grain | dh) & mask) {
            int rows = AV_CEIL_RSHIFT(dh, desc->log2_chroma_h);
            for (int p = 1; p <= 2 && dst->data[p]; p++)
                av_image_copy_plane(dst->data[p], dst->linesize[p], src->data[p], src->linesize[p],
                                    FFMIN(abs(dst->linesize[p]), abs(src->linesize[p])), rows);
        }
    }
    if (ret >= 0 && whole && palette(dst->format, 1) && dst->data[1] != src->data[1])
        memcpy(dst->data[1], src->data[1], AVPALETTE_SIZE);
    const AVPixFmtDescriptor *source_desc = av_pix_fmt_desc_get(src->format);
    unsigned rgb_planes = AV_PIX_FMT_FLAG_PLANAR | AV_PIX_FMT_FLAG_RGB;
    if (ret >= 0 && w == dw && h == dh && !profile &&
        (source_desc->flags & rgb_planes) == rgb_planes && (desc->flags & rgb_planes) == rgb_planes &&
        source_desc->nb_components != desc->nb_components && source_desc->comp[0].depth > 8 &&
        source_desc->comp[0].depth == desc->comp[0].depth) {
        /* 8.1.1 supplies a pixel count to its planar RGB-alpha byte-copy.
         * Equal strides cover earlier rows as a bulk copy, but the last row
         * is still short. The three color planes retain their full words. */
        for (int p = 0; p < 3; p++)
            av_image_copy_plane(dst->data[p], dst->linesize[p], src->data[p], src->linesize[p],
                                av_image_get_linesize(src->format, w, p), h);
    }
#endif
    uint64_t size = 7 * sizeof(int);
    if (ret >= 0) {
        for (int p = 0; p < plane_count(dst->format); p++) {
            int rows = plane_rows(dst->format, dh, p);
            size += sizeof(int) + (whole ? dst->buf[p]->size :
                     (storage ? 128 : 0) + (size_t)rows * row_bytes(dst->format, dw, p));
        }
    }
    fwrite(&size, sizeof(size), 1, stdout);
    word(ret);
    word(dst->width); word(dst->height); word(dst->format);
    word(dst->color_range); word(dst->colorspace);
    word(copy_backend);
    copy_backend = 0;
    if (ret >= 0) {
        for (int p = 0; p < plane_count(dst->format); p++) {
            word(src->data[p] == dst->data[p]);
            if (whole && storage != 3) {
                fwrite(dst->buf[p]->data, 1, dst->buf[p]->size, stdout);
            } else {
                int rows = plane_rows(dst->format, dh, p), bytes = row_bytes(dst->format, dw, p);
                if (whole && !palette(dst->format, p)) bytes = abs(dst->linesize[p]);
                if (storage) fwrite(dst->buf[p]->data, 1, 64, stdout);
                const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(dst->format);
                int tail = (d->flags & AV_PIX_FMT_FLAG_BITSTREAM) ? (dw * av_get_bits_per_pixel(d)) & 7 : 0;
                for (int y = 0; y < rows; y++) {
                    const uint8_t *row = dst->data[p] + (ptrdiff_t)y * dst->linesize[p];
                    if (tail && !whole) {
                        uint8_t visible = row[bytes - 1] & (0xff << (8 - tail));
                        fwrite(row, 1, bytes - 1, stdout); fwrite(&visible, 1, 1, stdout);
                    } else fwrite(row, 1, bytes, stdout);
                }
                if (storage) fwrite(dst->buf[p]->data + dst->buf[p]->size - 64, 1, 64, stdout);
            }
        }
    }
    av_frame_free(&src);
    av_frame_free(&dst);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (atoi(argv[1]) == 0) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_VERBOSE);
    av_log_set_callback(observe);
    char sf[64], df[64];
    int threads, unstable, w, h, dw, dh, storage, si, di, sp, dp;
    int fields, loc, profile;
    while (scanf("%d%d%63s%63s%d%d%d%d%d%d%d%d%d%d%d%d", &threads, &unstable, sf, df, &w, &h,
                 &dw, &dh, &storage, &si, &di, &sp, &dp, &fields, &loc, &profile) == 16) {
        SwsContext *ctx = profile == 8 ? sws_getContext(w, h, av_get_pix_fmt(sf), dw, dh, av_get_pix_fmt(df),
                                                    SWS_BICUBIC, NULL, NULL, NULL) : sws_alloc_context();
        if (!ctx) return 1;
        ctx->threads = threads;
        ctx->flags = SWS_BICUBIC | (unstable ? SWS_UNSTABLE : 0);
        for (int i = 0; i < ((profile >= 5 && profile <= 7) || profile == 9 ? 3 : 2); i++)
            exercise(ctx, sf, df, w, h, dw, dh, storage, si, di, sp, dp, fields, loc, profile, i);
        sws_free_context(&ctx);
        fflush(stdout);
    }
    return 0;
}
