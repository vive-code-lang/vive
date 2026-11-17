/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

enum { IMAGE_BYTES = 16384, BANK_BYTES = 2048 };

static int first_row(const AVPixFmtDescriptor *format, int plane, int h, int pitch)
{
    int shift = plane == 1 || plane == 2 ? format->log2_chroma_h : 0;
    int rows = (h + (1 << shift) - 1) >> shift;
    return pitch < 0 ? (rows - 1) * -pitch : 0;
}

static void frame(enum AVPixelFormat sf, enum AVPixelFormat df, int w, int h, int layout, unsigned flip)
{
    uint8_t arena[IMAGE_BYTES];
    for (size_t i = 0; i < sizeof(arena); i++) arena[i] = i * 71 + (i >> 4) * 113;
    const AVPixFmtDescriptor *from = av_pix_fmt_desc_get(sf), *to = av_pix_fmt_desc_get(df);
    const uint8_t *src[4] = {0};
    uint8_t *dst[4] = {0};
    int si[4] = {0}, di[4] = {0};
    int pitch = ((4 * w + 15) & ~15) + 16;
    for (int p = 0; p < av_pix_fmt_count_planes(sf); p++) {
        si[p] = (flip >> p & 1 ? -1 : 1) * (pitch + 8 * p);
        src[p] = arena + 512 + BANK_BYTES * p + first_row(from, p, h, si[p]);
    }
    for (int p = 0; p < av_pix_fmt_count_planes(df); p++) {
        int bank = layout == 3 ? (p + 1) % 4 : layout == 4 ? 0 : p;
        int base = layout == 0 || layout == 4 ? 8704 : 512;
        int delta = layout == 1 ? 1 : layout == 2 ? -3 : layout == 4 ? p : 0;
        di[p] = (flip >> (3 - p) & 1 ? -1 : 1) * (pitch + 8 * p);
        dst[p] = arena + base + BANK_BYTES * bank + delta + first_row(to, p, h, di[p]);
    }
    SwsContext *c = sws_getContext(w, h, sf, w, h, df, SWS_POINT, NULL, NULL, NULL);
    if (!c) exit(3);
    int result = sws_scale(c, src, si, 0, h, dst, di);
    fwrite(&result, sizeof(result), 1, stdout);
    fwrite(arena, sizeof(arena), 1, stdout);
    sws_freeContext(c);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    const enum AVPixelFormat pairs[][2] = {
        {AV_PIX_FMT_GBRP, AV_PIX_FMT_RGBA}, {AV_PIX_FMT_GBRAP, AV_PIX_FMT_RGB24},
        {AV_PIX_FMT_RGB24, AV_PIX_FMT_GBRP}, {AV_PIX_FMT_RGBA, AV_PIX_FMT_GBRAP},
        {AV_PIX_FMT_GBRP, AV_PIX_FMT_ARGB}, {AV_PIX_FMT_GBRP, AV_PIX_FMT_BGRA},
        {AV_PIX_FMT_GBRAP, AV_PIX_FMT_ABGR}, {AV_PIX_FMT_GBRAP, AV_PIX_FMT_BGR24},
        {AV_PIX_FMT_ARGB, AV_PIX_FMT_GBRAP}, {AV_PIX_FMT_BGRA, AV_PIX_FMT_GBRP},
        {AV_PIX_FMT_BGR24, AV_PIX_FMT_GBRAP}, {AV_PIX_FMT_RGB24, AV_PIX_FMT_GBRAP},
        {AV_PIX_FMT_YUV420P, AV_PIX_FMT_NV12}, {AV_PIX_FMT_NV21, AV_PIX_FMT_YUV420P},
        {AV_PIX_FMT_YUV444P, AV_PIX_FMT_NV24}, {AV_PIX_FMT_NV24, AV_PIX_FMT_YUV444P},
        {AV_PIX_FMT_YUVA444P, AV_PIX_FMT_NV42}, {AV_PIX_FMT_NV42, AV_PIX_FMT_YUV444P}
    };
    const int geometry[][2] = {{9, 8}, {16, 5}, {31, 9}};
    for (unsigned i = 0; i < sizeof(pairs) / sizeof(*pairs); i++)
        for (unsigned size = 0; size < sizeof(geometry) / sizeof(*geometry); size++)
            for (int layout = 0; layout < 5; layout++)
                for (int flip = 0; flip < 2; flip++)
                    frame(pairs[i][0], pairs[i][1], geometry[size][0], geometry[size][1], layout, flip ? 5 : 0);
    return 0;
}
