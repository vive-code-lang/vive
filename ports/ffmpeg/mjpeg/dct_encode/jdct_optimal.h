/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jdct.h"

void ff_mjpeg_encode_huffman_close(MJpegEncHuffmanContext *s, uint8_t bits[17],
                                   uint8_t values[], int capacity)
{
    /* There are 256 symbols and a pseudo-symbol, and at most twice that many
     * items at each of the 16 levels of a JPEG length-limited table. */
    uint8_t rank[257 * 8], stack[64 * 4], weights[2 * 514 * 8];
    uint8_t nodes[16 * 514 * 2], depths[257];
    av_assert0(vive_jpeg_dct_optimal((const uint8_t *)s->val_count, sizeof(s->val_count),
                                     bits, 17, values, capacity, rank, sizeof(rank),
                                     stack, sizeof(stack), weights, sizeof(weights), nodes,
                                     sizeof(nodes), depths, sizeof(depths), HAVE_BIGENDIAN));
}
