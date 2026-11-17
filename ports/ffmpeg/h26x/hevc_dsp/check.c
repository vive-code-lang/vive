/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the independently initialized stock callbacks and checked callbacks. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/hevc/dsp.h"
#include "hevc_dsp_adapter.h"

static uint32_t seed = 0xa5817c;
static unsigned next(void)
{
    seed = seed * 1664525u + 1013904223u;
    return seed >> 8;
}

static unsigned comparisons;
static void compare(const char *op, int depth, int side, int detail,
                    const void *a, const void *b, size_t n)
{
    const uint8_t *x = a, *y = b;
    comparisons++;
    for (size_t i = 0; i < n; i++)
        if (x[i] != y[i]) {
            fprintf(stderr, "%s depth=%d side=%d case=%d byte=%zu stock=%u Surface=%u\n",
                    op, depth, side, detail, i, x[i], y[i]);
            exit(1);
        }
}

static void blocks(HEVCDSPContext *a, HEVCDSPContext *b, int depth, int log)
{
    const int slot = log - 2, n = 1 << log, bytes = n * n * 2;
    int16_t input[32*32], stock[32*32], checked[32*32];
    for (int i = 0; i < n*n; i++)
        input[i] = i % 7 == 0 ? INT16_MIN : i % 7 == 1 ? INT16_MAX : next();
    /* The C butterflies' per-column coefficient cutoff is observable even
     * for full, nonzero coefficient blocks. Compare the full signed domain. */
    for (int limit = 1; limit <= n + 4; limit++) {
        memcpy(stock, input, bytes);
        memcpy(checked, input, bytes);
        a->idct[slot](stock, limit);
        b->idct[slot](checked, limit);
        compare("idct", depth, n, limit, stock, checked, bytes);
    }
    if (n == 4) {
        memcpy(stock, input, bytes); memcpy(checked, input, bytes);
        a->transform_4x4_luma(stock); b->transform_4x4_luma(checked);
        compare("intra luma", depth, n, 0, stock, checked, bytes);
    }
    for (int k = 0; k < 7; k++) {
        static const int dc[] = { INT16_MIN, -129, -1, 0, 1, 129, INT16_MAX };
        memcpy(stock, input, bytes); memcpy(checked, input, bytes);
        stock[0] = checked[0] = dc[k];
        a->idct_dc[slot](stock); b->idct_dc[slot](checked);
        compare("dc", depth, n, dc[k], stock, checked, bytes);
    }
    memcpy(stock, input, bytes); memcpy(checked, input, bytes);
    a->dequant(stock, log); b->dequant(checked, log);
    compare("dequant", depth, n, 0, stock, checked, bytes);
    for (int mode = 0; mode < 2; mode++) {
        memcpy(stock, input, bytes); memcpy(checked, input, bytes);
        a->transform_rdpcm(stock, log, mode); b->transform_rdpcm(checked, log, mode);
        compare("rdpcm", depth, n, mode, stock, checked, bytes);
    }

    uint16_t first[37*32], second[37*32];
    int pitch = 37 * (depth == 8 ? 1 : 2);
    for (int direction = -1; direction <= 1; direction += 2) {
        for (unsigned i = 0; i < sizeof(first)/sizeof(*first); i++)
            first[i] = depth == 8 ? next() : next() & ((1u << depth) - 1);
        memcpy(second, first, sizeof(first));
        int base = direction < 0 ? (n-1) * pitch : 0;
        a->add_residual[slot]((uint8_t *)first+base, input, direction*pitch);
        b->add_residual[slot]((uint8_t *)second+base, input, direction*pitch);
        compare("residual, including padding", depth, n, direction, first, second, sizeof(first));
    }
}

static void pcm(HEVCDSPContext *stock, HEVCDSPContext *checked, int depth)
{
    const int w = 13, h = 5, pitch = 36;
    uint8_t stream[160 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    for (int i = 0; i < 160; i++) stream[i] = next();
    for (int bits = 1; bits <= depth; bits++)
        for (int start = 0; start < 8; start++)
            for (int dir = -1; dir <= 1; dir += 2) {
                uint16_t a[90], b[90];
                GetBitContext in1, in2;
                memset(a, 0xa5, sizeof(a)); memcpy(b, a, sizeof(a));
                init_get_bits(&in1, stream, start + w*h*bits);
                skip_bits_long(&in1, start);
                in2 = in1;
                const int base = dir < 0 ? (h-1)*pitch : 0;
                stock->put_pcm((uint8_t *)a + base, dir*pitch, w, h, &in1, bits);
                checked->put_pcm((uint8_t *)b + base, dir*pitch, w, h, &in2, bits);
                compare("pcm plane", depth, bits, start, a, b, sizeof(a));
                const int a_pos = get_bits_count(&in1), b_pos = get_bits_count(&in2);
                compare("pcm cursor", depth, bits, start, &a_pos, &b_pos, sizeof(a_pos));
            }
}

int main(void)
{
    const int depths[] = {8, 9, 10, 12};
    av_force_cpu_flags(0);
    for (int i = 0; i < 4; i++) {
        HEVCDSPContext a, b;
        ff_hevc_dsp_init(&a, depths[i]);
        b = a;
        vive_hevc_reconstruction_init(&b, depths[i]);
        for (int log = 2; log <= 5; log++)
            blocks(&a, &b, depths[i], log);
        pcm(&a, &b, depths[i]);
    }
    printf("%u stock/Surface HEVC reconstruction comparisons matched\n", comparisons);
    return 0;
}
