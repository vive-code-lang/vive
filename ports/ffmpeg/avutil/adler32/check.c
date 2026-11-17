/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavutil/adler32.h"
#include <stdio.h>

/* Reduce after each input byte, as in the RFC 1950 definition. */
static AVAdler reference(AVAdler seed, const uint8_t *p, size_t n)
{
    uint32_t a = seed & 65535, b = seed >> 16;
    for (size_t i = 0; i < n; ++i) {
        a = (a + p[i]) % 65521;
        b = (b + a) % 65521;
    }
    return b << 16 | a;
}

int main(void)
{
    static const size_t lengths[] = { 0, 1, 7, 8, 9, 183, 184, 185, 5551, 5552, 5553, 11105 };
    static const AVAdler seeds[] = { 0, 1, 0xfff0fff0, 0xffffffff, 0xdeadbeef };
    uint8_t bytes[11105 + 8];
    unsigned cases = 0;
    for (size_t i = 0; i < sizeof(bytes); ++i)
        bytes[i] = i * 97 + (i >> 4);
    for (size_t k = 0; k < sizeof(seeds) / sizeof(*seeds); ++k) {
        if (av_adler32_update(seeds[k], NULL, 0) != seeds[k])
            return 1;
        for (size_t j = 0; j < sizeof(lengths) / sizeof(*lengths); ++j) {
            size_t n = lengths[j], cut = n / 2;
            for (size_t offset = 0; offset < 8; ++offset) {
                const uint8_t *p = bytes + offset;
                AVAdler expected = reference(seeds[k], p, n);
                AVAdler left = av_adler32_update(seeds[k], p, cut);
                if (av_adler32_update(seeds[k], p, n) != expected ||
                    av_adler32_update(left, p + cut, n - cut) != expected) {
                    fprintf(stderr, "seed=%x size=%zu offset=%zu\n", seeds[k], n, offset);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("%u whole and split updates matched RFC 1950\n", cases);
    return 0;
}
