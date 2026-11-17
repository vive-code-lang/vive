/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/golomb.h"
#include "libavcodec/h264data.h"
#include "libavcodec/mathops.h"
#include "stock_block.h"
#include "svq3_decoder_adapter.h"

static uint32_t rng(void)
{
    static uint32_t state = 44033;
    state = state * 1664525U + 1013904223U;
    return state;
}

int main(void)
{
    for (unsigned i = 0; i < 8192; ++i) {
        uint8_t data[128 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 }, ca[24] = { 0 }, cb[24] = { 0 };
        int16_t a[256], b[256];
        for (int j = 0; j < 128; ++j)
            data[j] = i % 13 ? rng() >> 24 : 0;
        for (int j = 0; j < 256; ++j)
            a[j] = rng() >> 16;
        memcpy(b, a, sizeof(a));
        unsigned initial = i % 8, type = i % 4, index = i / 4 % 3;
        unsigned end = initial + (i % 3 ? 1 + rng() % 990 : rng() % 71);
        if (type == 3) index = i / 4 % 2;
        GetBitContext ga, gb;
        init_get_bits(&ga, data, end);
        skip_bits(&ga, initial);
        gb = ga;
        int ra = svq3_decode_block(&ga, a, index, type);
        int rb = ff_vive_svq3_block(&gb, b, index, type);
        vive_ff_load_bits(ca, &ga);
        vive_ff_load_bits(cb, &gb);
        if (ra != rb || memcmp(ca, cb, sizeof(ca)) || memcmp(a, b, sizeof(a))) {
            fprintf(stderr, "SVQ3 block mismatch at trial %u, scan %u, first index %u\n", i, type, index);
            return 1;
        }
    }
    printf("8192 SVQ3 blocks matched with cached=%d unchecked=%d\n", CACHED_BITSTREAM_READER, UNCHECKED_BITSTREAM_READER);
    return 0;
}
