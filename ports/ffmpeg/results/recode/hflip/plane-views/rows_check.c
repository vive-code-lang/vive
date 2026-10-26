/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool vive_flip_plane(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                     uint64_t width, uint64_t rows, uint64_t src_step, uint64_t dst_step,
                     uint64_t bottom_up, uint64_t *written_rows);

static const uint8_t src[] = {1, 2, 3, 0xf0, 0xf1, 4, 5, 6, 0xf2, 0xf3, 7, 8, 9};

int main(void)
{
    uint8_t dst[19], expected[sizeof(dst)];
    for (unsigned reverse = 0; reverse < 2; reverse++) {
        uint64_t out = 44;
        memset(dst, 0x90, sizeof(dst));
        memcpy(expected, dst, sizeof(dst));
        for (unsigned y = 0; y < 3; y++)
            for (unsigned x = 0; x < 3; x++)
                expected[1 + y * 6 + x] = src[(reverse ? 2 - y : y) * 5 + 2 - x];
        assert(vive_flip_plane(src, sizeof(src), dst + 1, 15, 3, 3, 5, 6, reverse, &out));
        assert(out == 3 && !memcmp(dst, expected, sizeof(dst)));
    }

    static const struct {
        const char *name;
        size_t src_len, dst_len;
        uint64_t rows, src_step, dst_step;
        bool overlap;
    } refused[] = {
        {"short source",      12, 15, 3,          5,          6, false},
        {"short destination", 13, 14, 3,          5,          6, false},
        {"short src stride",  13, 15, 3,          2,          6, false},
        {"short dst stride",  13, 15, 3,          5,          2, false},
        {"huge row count",    13, 15, UINT64_MAX, 5,          6, false},
        {"huge src stride",   13, 15, 3,          UINT64_MAX, 6, false},
        {"overlap",           13, 15, 3,          5,          6, true},
    };

    for (size_t i = 0; i < sizeof(refused) / sizeof(*refused); i++) {
        uint64_t out = 99;
        const uint8_t *input = refused[i].overlap ? dst + 2 : src;
        memset(dst, 0x77, sizeof(dst));
        memcpy(expected, dst, sizeof(dst));
        assert(!vive_flip_plane(input, refused[i].src_len, dst + 1, refused[i].dst_len,
                                3, refused[i].rows, refused[i].src_step, refused[i].dst_step, 1, &out));
        assert(out == 99 && !memcmp(dst, expected, sizeof(dst)));
        printf("refused %s\n", refused[i].name);
    }

    uint64_t out = 99;
    assert(vive_flip_plane(src, 0, dst + 1, 0, 3, 0, 0, 0, 0, &out) && out == 0);
    puts("passed top-down, bottom-up, and empty planes");
    return 0;
}
