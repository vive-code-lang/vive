/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/integer.h"

typedef __uint128_t U128;
static uint64_t seed = UINT64_C(0x63e2d01bb87d4da9);
static unsigned observations;

static uint64_t random_word(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 7;
    return seed ^= seed << 17;
}

static U128 random_value(void)
{
    uint64_t high = random_word();
    return ((U128)high << 64) | random_word();
}

static AVInteger limbs(U128 value)
{
    AVInteger result;
    for (unsigned i = 0; i < AV_INTEGER_SIZE; ++i, value >>= 16)
        result.v[i] = value;
    return result;
}

static U128 number(AVInteger value)
{
    U128 result = 0;
    for (unsigned i = AV_INTEGER_SIZE; i; --i)
        result = (result << 16) | value.v[i - 1];
    return result;
}

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "case %u: %s\n", observations, #test); return 1; } ++observations; } while (0)

int main(int argc, char **argv)
{
    static const int shifts[] = { INT_MIN, -255, -128, -127, -65, -64, -63, -17, -16,
                                  -1, 0, 1, 15, 16, 63, 64, 65, 127, 128, 255, INT_MAX };
    const U128 sign = (U128)1 << 127;
    const U128 edges[] = { 0, 1, UINT16_MAX, UINT64_MAX, (U128)1 << 64, sign-1, sign, -1 };
    if (argc > 1) seed = strtoull(argv[1], NULL, 0);
    for (unsigned i = 0; i < 4096; ++i) {
        U128 a = i < 64 ? edges[i / 8] : random_value();
        U128 b = i < 64 ? edges[i % 8] : random_value();
        AVInteger x = limbs(a), y = limbs(b);
        U128 sa = a ^ sign, sb = b ^ sign, v = a;
        int top = -1;
        while (v) { ++top; v >>= 1; }
        CHECK(number(av_add_i(x, y)) == a + b);
        CHECK(number(av_sub_i(x, y)) == a - b);
        CHECK(number(av_mul_i(x, y)) == a * b);
        CHECK(av_cmp_i(x, y) == (sa > sb) - (sa < sb));
        CHECK(av_log2_i(x) == top);
        CHECK((uint64_t)av_i2int(x) == (uint64_t)a);
        CHECK(number(av_int2i((int64_t)a)) == (U128)(__int128)(int64_t)a);
        for (unsigned j = 0; j < sizeof(shifts)/sizeof(*shifts); ++j) {
            int k = shifts[j];
            U128 expected = k <= -128 || k >= 128 ? 0 : k < 0 ? a << -k : a >> k;
            CHECK(number(av_shr_i(x, k)) == expected);
        }
        /* The upstream divider expects a positive divisor and recursively
         * negates negative dividends. Its minimum has no positive image. */
        U128 d = b & (sign - 1);
        if (d && a != sign) {
            U128 magnitude = a & sign ? -a : a, q = magnitude / d, r = magnitude % d;
            if (a & sign) { q = -q; r = -r; }
            AVInteger quotient, divisor = limbs(d);
            CHECK(number(av_mod_i(&quotient, x, divisor)) == r);
            CHECK(number(quotient) == q);
            CHECK(number(av_mod_i(NULL, x, divisor)) == r);
            CHECK(number(av_div_i(x, divisor)) == q);
        }
    }
    printf("%u AVInteger observations\n", observations);
    return 0;
}
