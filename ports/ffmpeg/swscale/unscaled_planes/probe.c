/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_guard.h"
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/intreadwrite.h"
#include "libswscale/swscale.h"

static int packed_guard(int protect_source, int signs)
{
    enum { pitch = 64, width = 5, rows = 3, active = 15, bytes = pitch * (rows - 1) + active };
    uint8_t source_storage[rows * pitch], target_storage[rows * pitch], expected[bytes];
    uint8_t *source = protect_source ? sws_test_guarded_end(bytes + 16) : source_storage;
    uint8_t *target = protect_source ? target_storage : sws_test_guarded_end(bytes);
    size_t input_size = protect_source ? bytes + 16 : sizeof(source_storage);
    size_t target_size = protect_source ? sizeof(target_storage) : bytes;
    for (size_t i = 0; i < input_size; i++) source[i] = 33 * i + (i >> 3);
    memset(target, 0xd9, target_size);
    memset(expected, 0xd9, sizeof(expected));
    int sp[4] = { signs & 1 ? -pitch : pitch }, dp[4] = { signs & 2 ? -pitch : pitch };
    const uint8_t *src[4] = { source + (sp[0] < 0 ? 2 * pitch : 0) };
    uint8_t *dst[4] = { target + (dp[0] < 0 ? 2 * pitch : 0) };
    for (int y = 0; y < rows; y++) {
        int a = (sp[0] < 0 ? rows - y - 1 : y) * pitch;
        int b = (dp[0] < 0 ? rows - y - 1 : y) * pitch;
        int n = FFMIN(pitch, FFMIN(bytes - a, bytes - b));
        memcpy(expected + b, source + a, n);
    }
    SwsContext *c = sws_getContext(width, rows, AV_PIX_FMT_RGB24, width, rows, AV_PIX_FMT_RGB24,
                                   SWS_POINT, NULL, NULL, NULL);
    if (!c || sws_scale(c, src, sp, 0, rows, dst, dp) != rows) return 2;
    if (memcmp(target, expected, bytes)) return 3;
    sws_freeContext(c);
    return 0;
}

static int floating(void)
{
    const uint32_t lanes[] = {0, 0x80000000, 0x00000001, 0x80000001, 0x3f000000, 0x3f000001,
        0x3effffff, 0x3f800000, 0x3f800001, 0xbf800000, 0x47000000, 0x4f800000,
        0x5f800123, 0xdf800123, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345};
    const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    uint8_t output[sizeof(lanes)];
    int width = sizeof(lanes) / sizeof(*lanes);
    const uint8_t *src[4] = {(const uint8_t *)lanes};
    uint8_t *dst[4] = {output};
    int sp[4] = {sizeof(lanes)}, dp[4] = {width};
    SwsContext *c = sws_getContext(width, 1, AV_PIX_FMT_GRAYF32, width, 1, AV_PIX_FMT_GRAY8,
                                   SWS_POINT, NULL, NULL, NULL);
    if (!c) return 2;
    for (unsigned mode = 0; mode < sizeof(modes) / sizeof(*modes); mode++) {
        if (fesetround(modes[mode])) return 2;
        for (int seeded = 0; seeded < 2; seeded++) {
            feclearexcept(FE_ALL_EXCEPT);
            if (seeded) feraiseexcept(FE_DIVBYZERO);
            if (sws_scale(c, src, sp, 0, 1, dst, dp) != 1) return 3;
            int flags = fetestexcept(FE_ALL_EXCEPT);
            fwrite(output, width, 1, stdout);
            fwrite(&flags, sizeof(flags), 1, stdout);
        }
    }
    sws_freeContext(c);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 3) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    if (!strcmp(argv[2], "float")) return floating();
    if (argc != 4) return 1;
    return packed_guard(!strcmp(argv[2], "source"), atoi(argv[3]));
}
