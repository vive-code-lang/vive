/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Directly compare each installed slot with the portable FFmpeg callback. */
#include "libavcodec/h264qpel.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "h264_mc_luma_adapter.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned state = 264;
static void fill(uint8_t *data, size_t bytes, unsigned depth, unsigned pattern)
{
    const unsigned unit = 1 + (depth > 8), mask = (1u << depth) - 1;
    for (size_t i = 0; i < bytes; i += unit) {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        unsigned v = pattern ? (state & 1 ? mask : 0) : (state & mask);
        data[i] = v;
        if (unit == 2)
            data[i+1] = v >> 8;
    }
}

static void compare(const H264QpelContext *stock, const H264QpelContext *vive,
                    int depth, int idx, int phase, int avg, int sign, int pattern)
{
    const int side = 16 >> idx, unit = 1 + (depth > 8);
    const int x = phase & 3, y = phase >> 2;
    const int rows = side + (y ? 5 : 0), cols = side + (x ? 5 : 0);
    const int stride = sign * 32 * unit, pitch = abs(stride);
    const size_t sn = (rows-1) * pitch + cols * unit;
    const size_t dn = (side-1) * pitch + side * unit;
    const int soff = (sign == 1 ? 2 * !!y : rows-1-2*!!y) * pitch + 2 * !!x * unit;
    const int doff = sign == 1 ? 0 : (side-1) * pitch;
    uint8_t *src = malloc(sn), *original = malloc(sn);
    uint8_t *dst = malloc(dn), *actual = malloc(dn);
    fill(src, sn, depth, pattern);
    fill(dst, dn, depth, pattern);
    memcpy(original, src, sn);
    memcpy(actual, dst, dn);
    const qpel_mc_func (*p)[16] = avg ? stock->avg_h264_qpel_pixels_tab : stock->put_h264_qpel_pixels_tab;
    const qpel_mc_func (*q)[16] = avg ? vive->avg_h264_qpel_pixels_tab : vive->put_h264_qpel_pixels_tab;
    p[idx][phase](dst + doff, original + soff, stride);
    q[idx][phase](actual + doff, src + soff, stride);
    if (memcmp(dst, actual, dn) || memcmp(src, original, sn)) {
        fprintf(stderr, "mismatch depth=%d side=%d phase=%d avg=%d stride=%d pattern=%d\n",
                depth, side, phase, avg, stride, pattern);
        abort();
    }
    free(src); free(original); free(dst); free(actual);
}

static void refusals(void)
{
    uint8_t src[81], predicted[16], work[144], dest[16], initial[16];
    uint64_t pixels = 999;
    memset(src, 72, sizeof(src));
    memset(predicted, 215, sizeof(predicted));
    memcpy(initial, predicted, sizeof(initial));
    /* The diagonal needs a 9x9 source and 9x4 unrounded 32-bit intermediates. */
    av_assert0(!vive_h264_qpel_predict(src, 80, predicted, 16, work, 144, 9, 8, 4, 2, 2, &pixels));
    av_assert0(!vive_h264_qpel_predict(src, 81, predicted, 16, work, 143, 9, 8, 4, 2, 2, &pixels));
    av_assert0(!vive_h264_qpel_predict(src, 81, predicted, 15, work, 144, -9, 8, 4, 2, 2, &pixels));
    av_assert0(pixels == 999 && !memcmp(predicted, initial, sizeof(initial)));
    av_assert0(vive_h264_qpel_predict(src, 81, predicted, 16, work, 144, -9, 8, 4, 2, 2, &pixels));
    av_assert0(pixels == 16 && predicted[15] == 72);
    memset(dest, 215, sizeof(dest));
    pixels = 999;
    av_assert0(!vive_h264_qpel_write(predicted, 16, dest, 15, -4, 8, 4, 1, &pixels));
    av_assert0(pixels == 999 && !memcmp(dest, initial, sizeof(initial)));
}

int main(void)
{
    const int depths[] = { 8, 9, 10, 12, 14 };
    int count = 0;
    av_force_cpu_flags(0);
    for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); d++) {
        H264QpelContext ref, candidate;
        ff_h264qpel_init(&ref, depths[d]);
        vive_qpel_init(&candidate, depths[d]);
        for (int side = 0; side < 3; side++)
            for (int phase = 0; phase < 16; phase++)
                for (int avg = 0; avg < 2; avg++)
                    for (int sign = -1; sign <= 1; sign += 2)
                        for (int sample = 0; sample < 4; sample++) {
                            compare(&ref, &candidate, depths[d], side, phase, avg, sign, sample & 1);
                            count++;
                        }
    }
    refusals();
    printf("%d portable callback comparisons, four short-view refusals\n", count);
    return 0;
}
