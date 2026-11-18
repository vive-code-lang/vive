/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include "../test_guard.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libswscale/swscale.h"

struct SwsInternal;
void ff_hyscale_fast_c(struct SwsInternal *, int16_t *, int, const uint8_t *, int, int);
void ff_hcscale_fast_c(struct SwsInternal *, int16_t *, int16_t *, int,
                       const uint8_t *, const uint8_t *, int, int);

/* 1048 is the pinned 16.16 increment for these accepted dimensions. The last
 * interpolation needs source[32769+16], just outside AVFrame's 16 bytes. */
static int protected_edge(void)
{
    const int w = 32769, out = 2050128;
    uint8_t *d = calloc(out + 64, 1);
    uint8_t *src = sws_test_guarded_end(w + 16);
    if (!d) return 2;
    memset(src, 48, w + 16);
    av_force_cpu_flags(0);
    if (av_image_check_size(out, 1, 0, NULL) < 0) return 3;
    SwsContext *ctx = sws_getContext(w, 1, AV_PIX_FMT_GRAY8, out, 1, AV_PIX_FMT_GRAY8,
                                     SWS_FAST_BILINEAR, NULL, NULL, NULL);
    if (!ctx) return 4;
    const uint8_t *s[4] = {src};
    uint8_t *planes[4] = {d};
    int ss[4] = {w}, ds[4] = {out};
    if (sws_scale(ctx, s, ss, 0, 1, planes, ds) != 1) return 5;
    for (int i = 0; i < out; i++) if (d[i] != 48) return 6;
    sws_freeContext(ctx);
    free(d);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "guard")) return protected_edge();
    if (argc != 5) return 1;
    int w = atoi(argv[1]), out = atoi(argv[2]), inc = atoi(argv[3]), padding = atoi(argv[4]);
    uint8_t *src[2];
    int16_t *dst[3];
    for (int p = 0; p < 2; p++) {
        src[p] = malloc(w + 16);
        if (!src[p]) return 2;
        for (int i = 0; i < w; i++) src[p][i] = i * 73 + (i >> 2) * 19 + p * 107;
        memset(src[p] + w, padding, 16);
    }
    for (int p = 0; p < 3; p++) {
        dst[p] = malloc((out + 16) * sizeof(*dst[p]));
        if (!dst[p]) return 2;
        memset(dst[p], 0xa3, (out + 16) * sizeof(*dst[p]));
    }
    ff_hyscale_fast_c(NULL, dst[0] + 8, out, src[0], w, inc);
    ff_hcscale_fast_c(NULL, dst[1] + 8, dst[2] + 8, out, src[0], src[1], w, inc);
    for (int p = 0; p < 3; p++) {
        fwrite(dst[p], sizeof(*dst[p]), out + 16, stdout);
        free(dst[p]);
    }
    free(src[0]);
    free(src[1]);
    return 0;
}
