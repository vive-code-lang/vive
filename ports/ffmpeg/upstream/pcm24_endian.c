/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#undef HAVE_BIGENDIAN
#define HAVE_BIGENDIAN PCM24_BIGENDIAN
#include "pcm24_frame.h"

enum { MaxSamples = 2049, Guard = 7 };

static uint32_t sample_word(unsigned i)
{
    static const uint32_t edge[] = {0, 0x7fffffff, 0x80000000, 0xffffffff, 0xff80007e, 0x123456ef};
    return i < sizeof(edge) / sizeof(*edge) ? edge[i] : 0xa084fa39u * i + 0x937dbae1u;
}

static int test(int count)
{
    uint8_t input[Guard * 2 + 4 * MaxSamples], output[Guard * 2 + 3 * MaxSamples];
    uint8_t packed[sizeof(output)], decoded[sizeof(input)], expected[sizeof(input)];
    memset(input, 0xa5, sizeof(input));
    memset(packed, 0xa5, sizeof(packed));
    memset(expected, 0xa5, sizeof(expected));
    for (int i = 0; i < count; ++i) {
        uint32_t word = sample_word(i);
        for (int j = 0; j < 4; ++j) {
            unsigned shift = 8 * (PCM24_BIGENDIAN ? 3 - j : j);
            input[Guard + 4*i + j] = word >> shift;
            expected[Guard + 4*i + j] = (word & 0xffffff00u) >> shift;
        }
        for (int j = 0; j < 3; ++j)
            packed[Guard + 3*i + j] = word >> (24 - 8*j);
    }
    memset(output, 0xa5, sizeof(output));
    memset(decoded, 0xa5, sizeof(decoded));
    assert(vive_pcm24_encode(input + Guard, output + Guard, count) == 0);
    assert(!memcmp(output, packed, sizeof(output)));
    assert(vive_pcm24_decode(packed + Guard, decoded + Guard, count) == 0);
    assert(!memcmp(decoded, expected, sizeof(decoded)));
    return count;
}

static void check_incomplete(vive_pcm24_bulk *fn, size_t width, size_t out_width)
{
    const uint8_t src[8] = {0x80, 0x01, 0xff, 0x72, 0x2f, 0x14, 0x08, 0x91};
    uint8_t dst[16], untouched[16];
    memset(untouched, 0xa5, sizeof(untouched));
    memcpy(dst, untouched, sizeof(dst));
    uint64_t written = 0xfadecafe;
    for (size_t tail = 1; tail < width; ++tail) {
        assert(!fn(src, width + tail, dst + 1, sizeof(dst) - 2, &written));
        assert(written == 0xfadecafe && !memcmp(dst, untouched, sizeof(dst)));
    }
    assert(!fn(src, width, dst + 1, out_width - 1, &written));
    assert(written == 0xfadecafe && !memcmp(dst, untouched, sizeof(dst)));
}

int main(void)
{
    static const int counts[] = {0, 1, 3, 17, 127, 128, 129, 255, 256, 257, 1025, MaxSamples};
    check_incomplete(vive_decode_s24be, 3, 4);
    check_incomplete(vive_encode_s24be, 4, 3);
    for (unsigned i = 0; i < sizeof(counts)/sizeof(*counts); ++i)
        printf("%d\n", test(counts[i]));
}
