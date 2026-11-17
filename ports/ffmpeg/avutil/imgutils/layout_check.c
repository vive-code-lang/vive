/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compare the complete public output images against the pinned FFmpeg oracle. */
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/imgutils.h"
#include "libavutil/imgutils_internal.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void number(int64_t value)
{
    fwrite(&value, sizeof(value), 1, stdout);
}

static void diagnostic(void *opaque, int level, const char *format, va_list args)
{
    (void)opaque;
    char message[256];
    int len = vsnprintf(message, sizeof(message), format, args);
    number(level);
    number(len);
    fputs(message, stdout);
}

/* Later output writes can alias earlier stride reads, in either direction. */
static void overlapping_arrays(void)
{
    AVPixFmtDescriptor descriptor = {0};
    const int plane[] = {0, 1, 0, 2}, step[] = {8, 3, 7, 1};
    for (int i = 0; i < 4; i++) {
        descriptor.comp[i].plane = plane[i];
        descriptor.comp[i].step = step[i];
    }
    for (int gap = -3; gap <= 3; gap++) {
        int storage[12];
        for (int i = 0; i < 12; i++) storage[i] = 100 + i;
        av_image_fill_max_pixsteps(storage + 4, storage + 4 + gap, &descriptor);
        fwrite(storage, sizeof(storage), 1, stdout);
    }
    for (int gap = -3; gap <= 3; gap++) {
        union {
            size_t size[12];
            ptrdiff_t line[12];
        } storage;
        memset(&storage, 0, sizeof(storage));
        for (int i = 0; i < 12; i++) storage.line[i] = 5 + i;
        number(av_image_fill_plane_sizes(storage.size + 4, AV_PIX_FMT_YUV420P, 3, storage.line + 4 + gap));
        fwrite(&storage, sizeof(storage), 1, stdout);
    }
}

static void extents(void)
{
    static const int widths[] = { -1, 0, 1, 3, 65, INT_MAX / 6 + 1, INT_MAX - 7 };
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_RGB48BE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_PAL8,
        AV_PIX_FMT_NV12, AV_PIX_FMT_VAAPI, AV_PIX_FMT_NONE
    };
    for (unsigned f = 0; f < sizeof(formats) / sizeof(*formats); f++)
        for (unsigned w = 0; w < sizeof(widths) / sizeof(*widths); w++) {
            int stride[4] = { 101, 102, 103, 104 };
            number(av_image_fill_linesizes(stride, formats[f], widths[w]));
            fwrite(stride, sizeof(stride), 1, stdout);
            for (int p = 0; p < 4; p++)
                number(av_image_get_linesize(formats[f], widths[w], p));
        }
    const ptrdiff_t stride[][4] = { { 19, PTRDIFF_MAX, 7, 0 }, { 19, 11, PTRDIFF_MAX, 0 }, { -1, 0, 0, 0 } };
    for (unsigned i = 0; i < sizeof(stride) / sizeof(*stride); i++) {
        size_t size[] = { 101, 102, 103, 104 };
        number(av_image_fill_plane_sizes(size, AV_PIX_FMT_YUV420P, 9, stride[i]));
        fwrite(size, sizeof(size), 1, stdout);
    }
    number(av_image_check_size2(17, 39, 600, AV_PIX_FMT_RGB24, 1, NULL));
    number(av_image_check_size2(UINT_MAX, 2, INT64_MAX, AV_PIX_FMT_NONE, 3, NULL));
    number(av_image_check_sar(1, 3, (AVRational){1, 4}));
    number(av_image_check_sar(UINT_MAX, UINT_MAX, (AVRational){INT_MAX, INT_MAX - 1}));
    number(av_image_check_sar(0, 0, (AVRational){0, 1}));
}

static void palette_and_refusal(void)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_RGB8, AV_PIX_FMT_BGR8, AV_PIX_FMT_RGB4_BYTE, AV_PIX_FMT_BGR4_BYTE,
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8
    };
    for (unsigned i = 0; i < sizeof(formats) / sizeof(*formats); i++) {
        uint32_t rgba[256];
        memset(rgba, 0xa5, sizeof(rgba));
        number(avpriv_set_systematic_pal2(rgba, formats[i]));
        fwrite(rgba, sizeof(rgba), 1, stdout);
    }
    uint8_t sentinel[4];
    uint8_t *planes[] = { sentinel, sentinel + 1, sentinel + 2, sentinel + 3 };
    int lines[] = { 21, 22, 23, 24 };
    av_max_alloc(1);
    number(av_image_alloc(planes, lines, 65, 3, AV_PIX_FMT_YUV420P, 16));
    av_max_alloc(INT_MAX);
    fwrite(lines, sizeof(lines), 1, stdout);
    for (int i = 0; i < 4; i++)
        number(planes[i] == sentinel + i);
}

int main(void)
{
    av_log_set_callback(diagnostic);
    overlapping_arrays();
    extents();
    palette_and_refusal();
    return ferror(stdout);
}
