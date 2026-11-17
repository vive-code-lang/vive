/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Compare both cursor configurations with FFmpeg's actual MSB-first reader. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/golomb.h"

bool vive_h26x_golomb_probe(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *, uint64_t *);

static uint32_t seed = 0x113eed;
static size_t cases;

static uint32_t draw(void)
{
    seed = seed * 1664525 + 1013904223;
    return seed;
}

static void compare(const uint8_t *data, size_t available, int logical, int pos)
{
    for (unsigned kind = 0; kind < 4; ++kind) {
        GetBitContext gb;
        uint64_t expected, actual, next;
        if (init_get_bits(&gb, data, logical) < 0)
            abort();
        skip_bits_long(&gb, pos);
        int start = get_bits_count(&gb);
        switch (kind) {
        case 0: expected = get_ue_golomb(&gb); break;
        case 1: expected = get_ue_golomb_long(&gb); break;
        case 2: expected = get_se_golomb(&gb); break;
        default: expected = get_ue_golomb_31(&gb); break;
        }
        uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : logical + 8;
        if (!vive_h26x_golomb_probe(data, available, start, cap, kind, AVERROR_INVALIDDATA,
                                    &actual, &next) ||
            expected != actual || get_bits_count(&gb) != next) {
            fprintf(stderr, "read %u, logical %d at %d: stock %llu/%d, checked %llu/%llu\n",
                    kind, logical, start, (unsigned long long)expected, get_bits_count(&gb),
                    (unsigned long long)actual, (unsigned long long)next);
            exit(1);
        }
        ++cases;
    }
}

int main(void)
{
    uint8_t data[96];
    for (int trailing = 0; trailing <= 32; ++trailing) {
        for (int skip = 0; skip < 8; ++skip) {
            for (int tail = 0; tail < 256; ++tail) {
                memset(data, 0, sizeof(data));
                unsigned start = skip + trailing;
                data[start >> 3] = 1U << (7 - (start & 7));
                data[(start >> 3) + 1] = tail;
                int logical = 8 + (draw() % 65);
                compare(data, sizeof(data), logical, skip);
            }
        }
    }
    for (int i = 0; i < 20000; ++i) {
        for (unsigned j = 0; j < sizeof(data); ++j)
            data[j] = draw() >> 24;
        compare(data, sizeof(data), draw() % 120, draw() % 128);
    }
    printf("%zu MSB Golomb values and cursor positions agree (unchecked=%d)\n",
           cases, UNCHECKED_BITSTREAM_READER);
}
