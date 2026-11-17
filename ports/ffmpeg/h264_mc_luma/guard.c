/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare installed callbacks using FFmpeg as the independent reference. */
#include "libavcodec/h264qpel.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#define VIVE_SNOW_QPEL2
#include "h264_mc_luma_adapter.h"

void stock_qpel_init(H264QpelContext *, int);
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
        unsigned v = pattern == 2 ? state & 0xffff :
                     pattern == 1 ? (state & 1 ? mask : 0) : (state & mask);
        if (unit == 2) {
            uint16_t native = v;
            memcpy(data + i, &native, sizeof(native));
        } else {
            data[i] = v;
        }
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
    /* Allow FFmpeg SIMD to load whole vectors outside the mathematical taps. */
    uint8_t *src = malloc(sn), *padded = calloc(1, sn + 128), *original = padded + 64;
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
    free(src); free(padded); free(dst); free(actual);
}

/* Snow's 2x2 put block evaluates the same filter as the top-left corner of a
 * 4x4 AVC block. Retain the rest of the destination to catch wider stores. */
static unsigned snow_blocks(void)
{
    H264QpelContext stock;
    stock_qpel_init(&stock, 8);
    unsigned count = 0;
    for (int phase = 0; phase < 16; phase++) {
        for (int stride = -32; stride <= 32; stride += 64) {
            for (int pattern = 0; pattern < 2; pattern++) {
                uint8_t src[32 * 16], ref[32 * 8], expected[sizeof(ref)], actual[sizeof(ref)];
                const int at = (stride > 0 ? 1 : 5) * 32 + 8;
                uint8_t *from = src + (stride > 0 ? 4 : 10) * 32 + 4;
                fill(src, sizeof(src), 8, pattern);
                fill(ref, sizeof(ref), 8, pattern);
                memcpy(expected, ref, sizeof(ref));
                memcpy(actual, ref, sizeof(ref));
                stock.put_h264_qpel_pixels_tab[2][phase](ref + at, from, stride);
                memcpy(expected + at, ref + at, 2);
                memcpy(expected + at + stride, ref + at + stride, 2);
                vive_snow_qpel2[phase](actual + at, from, stride);
                av_assert0(!memcmp(actual, expected, sizeof(ref)));
                count++;
            }
        }
    }
    return count;
}

static void refusals(void)
{
    uint8_t src[81], predicted[16], work[144], dest[16], initial[16];
    uint64_t pixels = 999;
    memset(src, 72, sizeof(src));
    memset(predicted, 215, sizeof(predicted));
    memcpy(initial, predicted, sizeof(initial));
    /* The diagonal needs a 9x9 source and 9x4 unrounded 32-bit intermediates. */
    av_assert0(!vive_h264_qpel_predict(src, 80, predicted, 16, work, 144, 9, 8, 4, 2, 2, HAVE_BIGENDIAN, &pixels));
    av_assert0(!vive_h264_qpel_predict(src, 81, predicted, 16, work, 143, 9, 8, 4, 2, 2, HAVE_BIGENDIAN, &pixels));
    av_assert0(!vive_h264_qpel_predict(src, 81, predicted, 15, work, 144, -9, 8, 4, 2, 2, HAVE_BIGENDIAN, &pixels));
    av_assert0(pixels == 999 && !memcmp(predicted, initial, sizeof(initial)));
    av_assert0(vive_h264_qpel_predict(src, 81, predicted, 16, work, 144, -9, 8, 4, 2, 2, HAVE_BIGENDIAN, &pixels));
    av_assert0(pixels == 16 && predicted[15] == 72);
    memset(dest, 215, sizeof(dest));
    pixels = 999;
    av_assert0(!vive_h264_qpel_write(predicted, 16, dest, 15, -4, 8, 4, 1, HAVE_BIGENDIAN, &pixels));
    av_assert0(pixels == 999 && !memcmp(dest, initial, sizeof(initial)));
}

int main(void)
{
    const int depths[] = { 8, 9, 10, 12, 14, 0, 11, 16 };
    int count = 0;
    const int native = av_get_cpu_flags();
    av_force_cpu_flags(0);
    for (unsigned d = 0; d < sizeof(depths) / sizeof(*depths); d++) {
        H264QpelContext ref, candidate;
        stock_qpel_init(&ref, depths[d]);
        ff_h264qpel_init(&candidate, depths[d]);
        const int depth = d < 5 ? depths[d] : 8;
        for (int side = 0; side < 3; side++)
            for (int phase = 0; phase < 16; phase++)
                for (int avg = 0; avg < 2; avg++)
                    for (int sign = -1; sign <= 1; sign += 2)
                        for (int sample = 0; sample < 4; sample++) {
                            compare(&ref, &candidate, depth, side, phase, avg, sign, sample & 1);
                            count++;
                        }
    }
    /* Error concealment can write byte-wide DC values into 10-bit frames.
     * Both CPU tables must agree with their corresponding stock callbacks
     * even when a source or destination word exceeds nominal precision. */
    unsigned full_word = 0;
    for (int mode = 0; mode < 2; mode++) {
        H264QpelContext ref, candidate;
        av_force_cpu_flags(mode ? native : 0);
        stock_qpel_init(&ref, 10);
        ff_h264qpel_init(&candidate, 10);
        for (int side = 0; side < 3; side++)
            for (int phase = 0; phase < 16; phase++)
                for (int avg = 0; avg < 2; avg++)
                    for (int sign = -1; sign <= 1; sign += 2) {
                        compare(&ref, &candidate, 10, side, phase, avg, sign, 2);
                        full_word++;
                    }
    }
    av_force_cpu_flags(0);
    refusals();
    printf("%d portable callback comparisons, %u full-word 10-bit callbacks, %u Snow 2x2 blocks, four short-view refusals\n",
           count, full_word, snow_blocks());
    return 0;
}
