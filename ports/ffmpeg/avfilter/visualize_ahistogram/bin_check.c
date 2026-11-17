/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdbool.h>
#include "libavutil/intfloat.h"

/* Use the actual filter's bin callbacks with the stock compiler flags. */
#define ff_avf_ahistogram ff_reference_ahistogram
#include "libavfilter/avf_ahistogram.c"

bool vive_ahist_bin(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void)
{
    static int (*volatile reference[4])(float, int) = {
        get_lin_bin_abs, get_lin_bin_sign, get_log_bin_abs, get_log_bin_sign
    };
    static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    static const int widths[] = { 1, 2, 31, 80, 257, 1280 };
    static const uint32_t samples[] = {
        0, 0x80000000, 1, 0x00800000, 0x358637bd, 0x3e800000, 0xbe800000, 0x3f000000,
        0x3f7fffff, 0x3f800000, 0xbf800000, 0x3f800001, 0x7f800000, 0xff800000,
        0x7fc0ab45, 0xffc0002b, 0x7f80002b, 0xff80002b
    };
    unsigned checked = 0;
    for (size_t r = 0; r < FF_ARRAY_ELEMS(rounding); r++) {
        if (fesetround(rounding[r])) return 1;
        for (size_t w = 0; w < FF_ARRAY_ELEMS(widths); w++) {
            for (int mode = 0; mode < 4; mode++) {
                for (size_t i = 0; i < FF_ARRAY_ELEMS(samples); i++) {
                    uint64_t actual = 0;
                    int expected = reference[mode](av_int2float(samples[i]), widths[w]);
                    if (!vive_ahist_bin(samples[i], widths[w], mode / 2, mode % 2, &actual) ||
                        actual != (unsigned)expected) {
                        fprintf(stderr, "round=%d width=%d mode=%d bits=%08x bin=%"PRIu64" expected=%d\n",
                                rounding[r], widths[w], mode, samples[i], actual, expected);
                        return 1;
                    }
                    checked++;
                }
            }
        }
    }
    printf("ahistogram: %u native bin decisions matched in four rounding modes\n", checked);
    return 0;
}
