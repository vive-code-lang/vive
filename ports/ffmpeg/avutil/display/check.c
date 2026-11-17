/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/display.h"

static uint64_t bits(double x) { uint64_t v; memcpy(&v, &x, 8); return v; }
static double real(uint64_t x) { double v; memcpy(&v, &x, 8); return v; }

static void matrix(const int32_t *m)
{
    for (int i = 0; i < 9; i++) printf(" %08"PRIx32, (uint32_t)m[i]);
    putchar('\n');
}

int main(void)
{
    const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
    const double angles[] = {0., -0., 30., -37.25, 45., 90., -90., 180., -180., 270., 360.,
        720.125, 0x1p-1050, -0x1p-1022, 0x1p54, -0x1p180, 0x1p1019, 0x1.fffffffffffffp1023};
    const uint64_t nonfinite[] = {UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
                                 UINT64_C(0x7ff800000000005a), UINT64_C(0x7ff0000000000042)};
    uint32_t state = 7;
    for (unsigned mode = 0; mode < 4; mode++) {
        if (fesetround(modes[mode])) return 2;
        for (unsigned i = 0; i < sizeof(angles)/sizeof(*angles) + 4; i++) {
            double a = i < sizeof(angles)/sizeof(*angles) ? angles[i] :
                       real(nonfinite[i - sizeof(angles)/sizeof(*angles)]);
            int32_t m[9];
            memset(m, 0xa5, sizeof(m));
            feclearexcept(FE_ALL_EXCEPT);
            av_display_rotation_set(m, a);
            int exceptions = fetestexcept(FE_ALL_EXCEPT);
            printf("set %u %016"PRIx64" %d", mode, bits(a), exceptions); matrix(m);
        }
        for (unsigned i = 0; i < 160; i++) {
            int32_t m[9];
            for (unsigned j = 0; j < 9; j++) {
                state = state * UINT32_C(1664525) + UINT32_C(1013904223);
                m[j] = (int32_t)state;
            }
            if (i < 12) {
                if (i & 1) m[0] = m[3] = 0;
                if (i & 2) m[1] = m[4] = 0;
                if (i & 4) m[0] = INT32_MIN;
                if (i & 8) m[4] = INT32_MAX;
            }
            feclearexcept(FE_ALL_EXCEPT);
            double a = av_display_rotation_get(m);
            int exceptions = fetestexcept(FE_ALL_EXCEPT);
            printf("get %u %u %d %016"PRIx64"\n", mode, i, exceptions, bits(a));
            av_display_matrix_flip(m, i & 1 ? -2 : 0, i & 2 ? INT32_MIN : 0);
            printf("flip %u %u", mode, i); matrix(m);
        }
    }
    return 0;
}
