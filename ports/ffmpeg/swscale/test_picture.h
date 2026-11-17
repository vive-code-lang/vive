/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_TEST_PICTURE_H
#define VIVE_SWS_TEST_PICTURE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/buffer.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/pixdesc.h"

enum SwsTestPitch { SWS_TEST_INDEPENDENT, SWS_TEST_EQUAL, SWS_TEST_TIGHT };

static AVFrame *sws_test_picture_layout(enum AVPixelFormat fmt, int w, int h, int reverse,
                                        int output, enum SwsTestPitch layout)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(fmt);
    AVFrame *f = av_frame_alloc();
    if (!f || !desc) abort();
    f->format = fmt;
    f->width = w;
    f->height = h;
    f->color_range = desc->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    f->colorspace = desc->flags & AV_PIX_FMT_FLAG_RGB ? AVCOL_SPC_RGB : AVCOL_SPC_BT709;
    f->color_primaries = AVCOL_PRI_BT709;
    f->color_trc = AVCOL_TRC_BT709;
    f->chroma_location = AVCHROMA_LOC_LEFT;
    for (int p = 0; p < av_pix_fmt_count_planes(fmt); p++) {
        int bits = desc->flags & AV_PIX_FMT_FLAG_BAYER ? av_get_bits_per_pixel(desc) : desc->comp[0].depth;
        int bytes = bits > 8 ? 2 : 1;
        int chroma = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
        int height = AV_CEIL_RSHIFT(h, chroma), active = av_image_get_linesize(fmt, w, p);
        int pitch = active;
        if (layout != SWS_TEST_TIGHT) pitch += 32;
        if (layout == SWS_TEST_INDEPENDENT) pitch += 10 * p + (w == 5 && bytes == 2);
        f->buf[p] = av_buffer_alloc((size_t)pitch * height + 128);
        if (!f->buf[p]) abort();
        memset(f->buf[p]->data, output ? 0xd9 : 0xac, f->buf[p]->size);
        f->data[p] = f->buf[p]->data + 64;
        f->linesize[p] = pitch;
        if (reverse & (1 << p)) {
            f->data[p] += (height - 1) * pitch;
            f->linesize[p] = -pitch;
        }
        if (output) continue;
        for (int y = 0; y < height; y++) {
            uint8_t *row = f->data[p] + (ptrdiff_t)y * f->linesize[p];
            for (int sample = 0; sample < active / bytes; sample++) {
                unsigned n = (unsigned)(109 * sample + 71 * y + 23 * p + w + 1);
                unsigned mask = (1U << bits) - 1;
                unsigned v = n % 11 == 0 ? 0 : n % 13 == 0 ? mask : (n * 6079 + (n >> 4)) & mask;
                if (bytes == 1) row[sample] = v;
                else if (desc->flags & AV_PIX_FMT_FLAG_BE) AV_WB16(row + sample * 2, v);
                else AV_WL16(row + sample * 2, v);
            }
        }
    }
    return f;
}

static AVFrame *sws_test_picture(enum AVPixelFormat fmt, int w, int h, int reverse, int output)
{
    return sws_test_picture_layout(fmt, w, h, reverse, output, SWS_TEST_INDEPENDENT);
}

static void sws_test_write_frame(const AVFrame *dst, const int ret[2])
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(dst->format);
    int planes = av_pix_fmt_count_planes(dst->format);
    int active[4], rows[4];
    uint64_t visible = 0;
    for (int p = 0; p < planes; p++) {
        int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
        active[p] = av_image_get_linesize(dst->format, dst->width, p);
        rows[p] = AV_CEIL_RSHIFT(dst->height, sub);
        visible += (size_t)active[p] * rows[p];
    }
    uint64_t size = 2 * sizeof(*ret) + sizeof(visible) + visible;
    for (int p = 0; p < 4 && dst->buf[p]; p++) size += dst->buf[p]->size;
    fwrite(&size, sizeof(size), 1, stdout);
    fwrite(ret, 2 * sizeof(*ret), 1, stdout);
    fwrite(&visible, sizeof(visible), 1, stdout);
    for (int p = 0; p < planes; p++)
        for (int y = 0; y < rows[p]; y++)
            fwrite(dst->data[p] + (ptrdiff_t)y * dst->linesize[p], 1, active[p], stdout);
    for (int p = 0; p < 4 && dst->buf[p]; p++) fwrite(dst->buf[p]->data, 1, dst->buf[p]->size, stdout);
}
#endif
