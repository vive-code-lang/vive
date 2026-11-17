/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/csp.h"
#include "libavutil/intfloat.h"

/* Invoke the public callbacks through the ABI with all four rounding modes.
   The transcript captures every output bit, including zero signs and NaN
   payloads, plus the floating exceptions and errno visible to the caller. */
static uint64_t input[256];
static unsigned used;
static const int rounding[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
static const struct { double white, black; } displays[] = {
    { 100, 0.1 }, { 1000, 0 }, { 10000, 0.0001 }, { 48, 0.048 }, { 1, 0 },
    { 1, 1 }, { 0, 0 }, { 0, 1 }, { -1, 0.1 }, { 1000, -0.01 }, { 1, 2 },
    { INFINITY, 0 }, { 100, INFINITY }, { NAN, 1 }, { 100, NAN },
};

static void make_input(void)
{
    const double edge[] = {
        -4, -1, -0.02025, -0.018053968510807, -4.5 * 0.018053968510807, -0.0045,
        0, 0.0031308, 0.00316227766, 0.01, 0.018053968510807, 0.0228,
        4.5 * 0.018053968510807, 4 * 0.0228, 12.92 * 0.0031308,
        1.0 / 12, 0.125, 0.181, 0.5, 1, 4, 48, 100, 1000, 10000,
    };
    const uint64_t special[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x8000000000000001),
        UINT64_C(0x7fefffffffffffff), UINT64_C(0xffefffffffffffff),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
        UINT64_C(0x7ff8000000000171), UINT64_C(0xfff8000000000319),
        UINT64_C(0x7ff0000000000717), UINT64_C(0xfff0000000000193),
    };
    for (unsigned i = 0; i < sizeof(edge)/sizeof(*edge); i++) {
        input[used++] = av_double2int(nextafter(edge[i], -INFINITY));
        input[used++] = av_double2int(edge[i]);
        input[used++] = av_double2int(nextafter(edge[i], INFINITY));
    }
    for (unsigned i = 0; i < sizeof(special)/sizeof(*special); i++) input[used++] = special[i];
    uint64_t state = 19;
    for (unsigned i = 0; i < 63; i++) {
        state = state * UINT64_C(6364136223846793005) + 1;
        if (i & 1) input[used++] = state;
        else input[used++] = av_double2int((double)(state >> 11) * 0x1p-52 - 0.25);
    }
}

int main(void)
{
    av_csp_trc_function trc_seen[520] = { NULL };
    av_csp_eotf_function eotf_seen[520] = { NULL };
    int trc_count = 1, eotf_count = 1;
    make_input();
    for (int kind = -2; kind < 260; kind++) for (int inverse = 0; inverse < 2; inverse++) {
        av_csp_trc_function transfer = inverse ? av_csp_trc_func_inv_from_id(kind) : av_csp_trc_func_from_id(kind);
        av_csp_eotf_function display = inverse ? av_csp_itu_eotf_inv(kind) : av_csp_itu_eotf(kind);
        int t = 0, d = 0;
        while (t < trc_count && trc_seen[t] != transfer) t++;
        while (d < eotf_count && eotf_seen[d] != display) d++;
        if (t == trc_count) trc_seen[trc_count++] = transfer;
        if (d == eotf_count) eotf_seen[eotf_count++] = display;
        printf("callbacks %d %d %d %d\n", kind, inverse, t, d);
        if (!transfer && !display) continue;
        for (unsigned mode = 0; mode < 4; mode++) {
            if (fesetround(rounding[mode])) return 1;
            if (transfer) for (unsigned i = 0; i < used; i++) {
                feclearexcept(FE_ALL_EXCEPT);
                errno = 0;
                double value = transfer(av_int2double(input[i]));
                int error = errno, flags = fetestexcept(FE_ALL_EXCEPT);
                printf("curve %d %d %u %016" PRIx64 " %016" PRIx64 " %x %d\n",
                       kind, inverse, mode, input[i], av_double2int(value), flags, error);
            }
            if (display) for (unsigned k = 0; k < sizeof(displays)/sizeof(*displays); k++)
                for (unsigned i = 0; i < used; i += 3) {
                    uint64_t a = input[i], b = input[(i * 3 + 11) % used], c = input[(i * 5 + 7) % used];
                    if (i == 81 || i == 84) {
                        a = i == 81 ? UINT64_C(0x7ff8000000000007) : UINT64_C(0x7ff0000000000007);
                        b = UINT64_C(0xfff8000000000015);
                        c = UINT64_C(0x7ff8000000000023);
                    }
                    double rgb[3] = { av_int2double(a), av_int2double(b), av_int2double(c) };
                    feclearexcept(FE_ALL_EXCEPT);
                    errno = 0;
                    display(displays[k].white, displays[k].black, rgb);
                    int error = errno, flags = fetestexcept(FE_ALL_EXCEPT);
                    printf("display %d %d %u %u %u %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %x %d\n",
                           kind, inverse, mode, k, i, av_double2int(rgb[0]), av_double2int(rgb[1]),
                           av_double2int(rgb[2]), flags, error);
                }
        }
    }
    return fesetround(FE_TONEAREST) != 0;
}
