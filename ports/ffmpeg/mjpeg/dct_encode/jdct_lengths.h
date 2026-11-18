/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Bind the upstream optimality test's private helper. Its examples include
 * arbitrary depth limits and explicit zero-weight symbols. */
#include "libavutil/intreadwrite.h"
#include "jdct.h"

typedef struct PTable {
    int value;
    int prob;
} PTable;

static void mjpegenc_huffman_compute_bits(PTable *entries, uint8_t *counts, int size, int limit)
{
    uint8_t rank[257 * 8], stack[64 * 4], weights[2 * 514 * 8];
    uint8_t nodes[16 * 514 * 2], depths[257];
    for (int i = 0; i < size; i++)
        AV_WL64(rank + i * 8, ((uint64_t)entries[i].prob << 16) | entries[i].value);
    av_assert0(vive_jpeg_dct_length_histogram(rank, sizeof(rank), stack, sizeof(stack),
              weights, sizeof(weights), nodes, sizeof(nodes), depths, sizeof(depths),
              counts, limit + 1, size, limit));
    for (int i = 0; i < size; i++) {
        uint64_t order = AV_RL64(rank + i * 8);
        entries[i].value = order & 65535;
        entries[i].prob = order >> 16;
    }
}
