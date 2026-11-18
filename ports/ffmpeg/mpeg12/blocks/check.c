/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/mpeg12dec.h"

static uint32_t next(uint32_t *state)
{
    return *state = *state * 1664525u + 1013904223u;
}

int main(void)
{
    uint32_t seed = 12345;
    uint8_t packet[512 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, scan[64];
    uint16_t matrix[64];
    int good = 0, damaged = 0;
    ff_mpeg12_init_vlcs();
    for (int i = 0; i < 64; i++) {
        scan[i] = (i * 17) & 63;
        matrix[i] = 1 + ((i * 27) & 255);
    }
    for (int k = 0; k < 8192; k++) {
        for (int i = 0; i < 512; i++)
            packet[i] = next(&seed) >> 24;
        if (k % 4 == 0)
            for (int i = 1; i < 256; i++)
                packet[i] = 0;
        GetBitContext gb;
        _Alignas(32) int16_t block[64];
        for (int i = 0; i < 64; i++)
            block[i] = (int)(next(&seed) >> 23) - 256;
        int dc[] = { k % 145, 179 - k % 90, k % 31 - 162 };
        init_get_bits8(&gb, packet, 512);
        skip_bits(&gb, k & 15);
        int ret = ff_mpeg1_decode_block_intra(&gb, matrix, scan, dc, block, k % 6, 1 + k % 31);
        good += ret >= 0;
        damaged += ret < 0;
        int32_t trace[] = { ret, get_bits_count(&gb), dc[0], dc[1], dc[2] };
        fwrite(trace, sizeof(trace), 1, stdout);
        fwrite(block, sizeof(block), 1, stdout);
    }
    fprintf(stderr, "%d complete and %d damaged coefficient blocks\n", good, damaged);
    return ferror(stdout) || !good || !damaged;
}
