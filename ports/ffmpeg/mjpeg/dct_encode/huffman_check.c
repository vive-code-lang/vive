/* Compare the registered writer with FFmpeg's original package-merge implementation. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mjpegenc_huffman.h"
#include "jdct.h"

void original_huffman(MJpegEncHuffmanContext *, uint8_t [17], uint8_t *, int);

static uint32_t state = 0x6338ace1;
static uint32_t random_word(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static void compare(MJpegEncHuffmanContext *counts, int capacity)
{
    uint8_t reference[17], checked[17], swapped[17];
    uint8_t a[256], b[256], c[256], foreign[1024];
    uint8_t rank[257 * 8], stack[64 * 4], weights[2 * 514 * 8], nodes[16 * 514 * 2], depths[257];
    memset(a, 0xa7, sizeof(a));
    memcpy(b, a, sizeof(b));
    memcpy(c, a, sizeof(c));
    original_huffman(counts, reference, a, capacity);
    ff_mjpeg_encode_huffman_close(counts, checked, b, capacity);
    /* The native writer also admits a big-endian histogram. */
    for (int j = 0; j < 256; j++) {
        uint32_t value = counts->val_count[j];
        for (int k = 0; k < 4; k++)
            foreign[j * 4 + k] = value >> (24 - 8 * k);
    }
    assert(vive_jpeg_dct_optimal(foreign, sizeof(foreign), swapped, 17, c, capacity,
                                 rank, sizeof(rank), stack, sizeof(stack), weights, sizeof(weights),
                                 nodes, sizeof(nodes), depths, sizeof(depths), 1));
    assert(!memcmp(reference, checked, 17) && !memcmp(reference, swapped, 17));
    assert(!memcmp(a, b, 256) && !memcmp(a, c, 256));
}

int main(void)
{
    unsigned cases = 0;
    for (int n = 0; n <= 256; n++) {
        for (int pattern = 0; pattern < 8; pattern++) {
            MJpegEncHuffmanContext ctx = {0};
            uint32_t stride = random_word() | 1;
            for (int j = 0; j < n; j++) {
                uint32_t symbol = (stride * j) & 255;
                uint32_t value;
                switch (pattern) {
                case 0: value = 1; break;
                case 1: value = j + 1; break;
                case 2: value = n - j; break;
                case 3: value = 1 + j % 3; break;
                case 4: value = 1 + (random_word() & 15); break;
                case 5: value = 1u << (j % 19); break;
                case 6: value = j ? 1 : 1u << 25; break;
                default: value = 1 + (random_word() & 65535); break;
                }
                ctx.val_count[symbol] = value;
            }
            compare(&ctx, n <= 12 ? 12 : 256);
            cases++;
        }
    }
    uint8_t widths[256], costs[128 * 64];
    for (int i = 0; i < 256; i++)
        widths[i] = random_word() % 17;
    memset(costs, 0xa7, sizeof(costs));
    assert(vive_jpeg_dct_trellis(widths, sizeof(widths), costs, sizeof(costs)));
    for (int run = 0; run < 64; run++) {
        for (int i = 0; i < 128; i++) {
            int magnitude = i < 64 ? 64 - i : i - 64, n = 0;
            for (int k = magnitude; k; k >>= 1)
                n++;
            int expected = n ? (run / 16) * widths[240] + widths[(run % 16) * 16 + n] + n : 0xa7;
            assert(costs[128 * run + i] == expected);
        }
    }
    printf("%u native and big-endian optimal tables, %zu trellis costs\n", cases, sizeof(costs));
}
