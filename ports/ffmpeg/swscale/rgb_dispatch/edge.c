/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale.h"
#include "../test_guard.h"

/* The stock oracle has explicit tail backing. The checked output ends at
 * a protected page, including when the source overlaps its final row. */
int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    enum AVPixelFormat source = av_get_pix_fmt(argv[2]);
    int guarded = !strcmp(argv[3], "tight");
    int sliced = atoi(argv[4]), offset = atoi(argv[5]);
    const int width = 16, height = 3, output_step = 4;
    int step = av_pix_fmt_desc_get(source)->comp[0].step;
    int ss = width * step + 9, ds = width * output_step + 5;
    int count = (height - 1) * ds + width * output_step;
    uint8_t *base = guarded ? sws_test_guarded_end(count + 32) : av_malloc(count + 96);
    if (!base) return 2;
    uint8_t *dst = base + 32, *src = dst + offset;
    for (int i = 0; i < count + 32; i++) base[i] = (73 * i + i / 9) & 255;
    struct SwsContext *c = sws_getContext(width, height, source, width, height, AV_PIX_FMT_ARGB,
                                          SWS_POINT, NULL, NULL, NULL);
    if (!c) return 2;
    int strides[] = {ss, 0, 0, 0}, output_strides[] = {ds, 0, 0, 0};
    uint8_t *target[] = {dst, NULL, NULL, NULL};
    for (int y = 0; y < height;) {
        int rows = sliced ? 1 : height;
        const uint8_t *input[] = {src + y * ss, NULL, NULL, NULL};
        if (sws_scale(c, input, strides, y, rows, target, output_strides) != rows) return 2;
        y += rows;
    }
    if (fwrite(dst, count, 1, stdout) != 1) return 2;
    sws_freeContext(c);
    if (!guarded) av_free(base);
    return 0;
}
