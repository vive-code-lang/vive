/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../test_frame.h"
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/log.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"

enum { IMAGE_BYTES = 16384, BANK_BYTES = 2048 };
static int backed, visible, slice_rows, color_controls;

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
    int active = 4 * w;
    for (int p = 0; p < 4; p++) {
        int a = av_image_get_linesize(sf, w, p), b = av_image_get_linesize(df, w, p);
        if (a > active) active = a;
        if (b > active) active = b;
    }
    int pitch = ((active + 15) & ~15) + 16;
    for (int p = 0; p < av_pix_fmt_count_planes(sf); p++) {
        si[p] = (flip >> p & 1 ? -1 : 1) * (pitch + 8 * p);
        src[p] = arena + 512 + BANK_BYTES * p + first_row(from, p, h, si[p]);
    }
    for (int p = 0; p < av_pix_fmt_count_planes(df); p++) {
        int bank = layout == 3 ? (p + 1) % 4 : layout == 4 ? 0 :
                   layout == 9 ? 2 : layout == 10 ? 3 : p;
        int base = layout == 0 || layout == 4 || layout == 12 ? 8704 : 512;
        int delta = layout == 1 ? 1 : layout == 2 ? -3 : layout == 4 ? p :
                    layout == 5 ? 2 : layout == 6 ? -4 : layout == 7 ? 10 : layout == 8 ? -16 : 0;
        int step = layout == 12 || layout == 13 ? FFMAX(1, av_image_get_linesize(df, w, p) / 2)
                                               : pitch + 8 * p;
        di[p] = (flip >> (3 - p) & 1 ? -1 : 1) * step;
        dst[p] = arena + base + BANK_BYTES * bank + delta + first_row(to, p, h, di[p]);
    }
    SwsContext *c = sws_getContext(w, h, sf, w, h, df, SWS_POINT, NULL, NULL, NULL);
    if (!c) exit(3);
    if (color_controls) {
        const int *matrix = sws_getCoefficients(SWS_CS_ITU709);
        int contrast = color_controls == 2 ? 48000 : 75621;
        int saturation = color_controls == 2 ? 81000 : 55123;
        if (sws_setColorspaceDetails(c, matrix, color_controls == 2, matrix, 0,
                                     color_controls == 2 ? -7103 : 9512, contrast, saturation) < 0)
            abort();
    }
    if (backed) {
        uint8_t *storage[4] = {arena, arena, arena, arena};
        size_t input[4] = {0}, output[4] = {0};
        for (int p = 0; p < av_pix_fmt_count_planes(sf); ++p) input[p] = sizeof(arena);
        for (int p = 0; p < av_pix_fmt_count_planes(df); ++p) output[p] = sizeof(arena);
        AVFrame *in = sws_fixture_borrow_frame(sf, w, h, (uint8_t *const *)src, si, storage, input);
        AVFrame *out = sws_fixture_borrow_frame(df, w, h, dst, di, storage, output);
        if (sws_frame_start(c, out, in) < 0) abort();
        av_frame_free(&in);
        av_frame_free(&out);
    }
    int result = 0;
    for (int y = 0; y < h;) {
        int rows = slice_rows ? FFMIN(slice_rows, h - y) : h;
        const uint8_t *part[4] = {0};
        for (int p = 0; p < av_pix_fmt_count_planes(sf); p++) {
            int ch = p == 1 || p == 2 ? from->log2_chroma_h : 0;
            part[p] = src[p] + (ptrdiff_t)(y >> ch) * si[p];
        }
        int done = sws_scale(c, part, si, y, rows, dst, di);
        if (done < 0) { result = done; break; }
        result += done;
        y += rows;
    }
    if (backed) sws_frame_end(c);
    fwrite(&result, sizeof(result), 1, stdout);
    if (visible) {
        uint8_t active[IMAGE_BYTES] = {0};
        for (int p = 0; p < av_pix_fmt_count_planes(df); ++p) {
            int shift = p == 1 || p == 2 ? to->log2_chroma_h : 0;
            int rows = AV_CEIL_RSHIFT(h, shift);
            size_t bytes = av_image_get_linesize(df, w, p);
            for (int j = 0; j < rows; ++j) {
                uint8_t *row = dst[p] + (ptrdiff_t)j * di[p];
                memcpy(active + (row - arena), row, bytes);
            }
        }
        fwrite(active, sizeof(active), 1, stdout);
    } else {
        fwrite(arena, sizeof(arena), 1, stdout);
    }
    sws_freeContext(c);
}

int main(int argc, char **argv)
{
    if (argc < 2 || argc > 6) return 2;
    if (strcmp(argv[1], "1")) {
        unsigned caps = 0;
        if (strcmp(argv[1], "0") && av_parse_cpu_caps(&caps, argv[1]) < 0) return 5;
        av_force_cpu_flags(caps);
    }
    if (argc > 3) av_log_set_level(AV_LOG_ERROR);
    backed = argc > 3 && !strcmp(argv[3], "backed");
    visible = argc > 3 && !strcmp(argv[3], "raw-visible");
    slice_rows = argc > 4 ? atoi(argv[4]) : 0;
    color_controls = argc > 5 ? atoi(argv[5]) : 0;
    if (argc >= 3) {
        char source[64], target[64];
        int w, h, layout, flip;
        while (scanf("%63s %63s %d %d %d %d", source, target, &w, &h, &layout, &flip) == 6) {
            enum AVPixelFormat sf = av_get_pix_fmt(source), df = av_get_pix_fmt(target);
            if (sf < 0 || df < 0) return 4;
            frame(sf, df, w, h, layout, flip);
        }
        return 0;
    }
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
