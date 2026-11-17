/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the installed public swscale ABI. Each record is compared by a
 * separately linked stock process, including row counts and plane padding. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

typedef struct Picture {
    uint8_t *data[4], *allocation[4];
    int stride[4], height[4];
    size_t size[4];
} Picture;

static void alloc_picture(Picture *image, enum AVPixelFormat format, int w, int h,
                          int invert, int padding, int write_only)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(format);
    int planes = av_pix_fmt_count_planes(format);
    for (int p = 0; p < planes; p++) {
        int active = av_image_get_linesize(format, w, p);
        int ch = (p == 1 || p == 2) ? desc->log2_chroma_h : 0;
        int rows = (h + (1 << ch) - 1) >> ch;
        int stride = active + padding * (1 + p);
        image->height[p] = rows;
        image->size[p] = (size_t)stride * rows + 128;
        uint8_t *raw = av_malloc(image->size[p]);
        if (!raw) abort();
        image->allocation[p] = raw;
        for (size_t i = 0; i < image->size[p]; i++)
            raw[i] = write_only ? 0xd9 : (i * 73 + (i >> 2) * 11 + p * 19 + w) & 255;
        image->data[p] = raw + 64;
        image->stride[p] = stride;
        if (invert & (1 << p)) {
            image->data[p] += (rows - 1) * stride;
            image->stride[p] = -stride;
        }
    }
}

static void done(Picture *image)
{
    for (int p = 0; p < 4; p++)
        av_free(image->allocation[p]);
}

static void convert(enum AVPixelFormat sf, enum AVPixelFormat df, int w, int h,
                    int si, int di, int padding, int split, int bottom, int dw, int dh, int flags)
{
    Picture in = {0}, out = {0};
    const AVPixFmtDescriptor *src = av_pix_fmt_desc_get(sf);
    alloc_picture(&in, sf, w, h, si, padding, 0);
    alloc_picture(&out, df, dw, dh, di, padding, 1);
    struct SwsContext *ctx = sws_getContext(w, h, sf, dw, dh, df, flags, NULL, NULL, NULL);
    if (!ctx) abort();
    int slices = split ? 2 : 1;
    uint64_t record_size = sizeof(int) * slices;
    for (int p = 0; p < 4; p++) record_size += out.size[p];
    fwrite(&record_size, sizeof(record_size), 1, stdout);
    for (int i = 0; i < slices; i++) {
        int second = split && (bottom ? !i : i);
        int y = second ? split : 0;
        int rows = second ? h - split : (split ? split : h);
        const uint8_t *slice[4] = {0};
        for (int p = 0; p < 4; p++) {
            if (!in.data[p]) continue;
            int ch = (p == 1 || p == 2) ? src->log2_chroma_h : 0;
            slice[p] = in.data[p] + (ptrdiff_t)(y >> ch) * in.stride[p];
        }
        int count = sws_scale(ctx, slice, in.stride, y, rows, out.data, out.stride);
        fwrite(&count, sizeof(count), 1, stdout);
    }
    for (int p = 0; p < 4; p++)
        fwrite(out.allocation[p], 1, out.size[p], stdout);
    sws_freeContext(ctx);
    done(&out);
    done(&in);
}

static void palette(void)
{
    uint8_t src[272], dst[1120], values[1024];
    for (size_t i = 0; i < sizeof(src); i++) src[i] = i * 157;
    for (size_t i = 0; i < sizeof(values); i++) values[i] = i * 73 + (i >> 2) * 5;
    for (int width = -1; width <= 271; width += width < 6 ? 1 : 11) {
        for (int b = 3; b <= 4; b++) {
            memset(dst, 0xe8, sizeof(dst));
            if (b == 4) sws_convertPalette8ToPacked32(src, dst + 16, width, values);
            else        sws_convertPalette8ToPacked24(src, dst + 16, width, values);
            fwrite(dst, sizeof(dst), 1, stdout);
        }
    }
    uint32_t aligned[512];
    uint8_t *bytes = (uint8_t *)aligned;
    const int overlap[][3] = {{0, 4, 256}, {32, 0, 512}, {300, 0, 4},
                              {8, 512, 0}, {0, 0, 0}, {192, 256, 128}};
    for (int b = 3; b <= 4; b++) {
        for (size_t j = 0; j < sizeof(overlap) / sizeof(*overlap); j++) {
            const int *pos = overlap[j];
            for (size_t i = 0; i < sizeof(aligned); i++) bytes[i] = 7 * i + (i >> 3);
            if (b == 4) sws_convertPalette8ToPacked32(bytes + pos[0], bytes + pos[1], 64, bytes + pos[2]);
            else        sws_convertPalette8ToPacked24(bytes + pos[0], bytes + pos[1], 64, bytes + pos[2]);
            fwrite(bytes, sizeof(aligned), 1, stdout);
        }
    }
}

int main(int argc, char **argv)
{
    if (argc < 2) return 1;
    if (atoi(argv[1]) == 0) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_ERROR);
    if (argc == 3 && !strcmp(argv[2], "palette")) {
        palette();
        return 0;
    }
    char sf[64], df[64];
    int w, h, si, di, pad, split, bottom, dw, dh, flags;
    while (scanf("%63s %63s%d%d%d%d%d%d%d%d%d%d", sf, df, &w, &h, &si, &di, &pad,
                 &split, &bottom, &dw, &dh, &flags) == 12) {
        convert(av_get_pix_fmt(sf), av_get_pix_fmt(df), w, h, si, di, pad, split, bottom,
                dw, dh, flags);
        fflush(stdout);
    }
    return 0;
}
