/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../../swscale/test_guard.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"
#include <stdio.h>
#include <string.h>

static void reflect(uint8_t *output, const uint8_t *half, enum AVTXType type, int n, size_t width)
{
    memcpy(output + (n/2)*width, half, n*width);
    for (int i = 0; i < n/2; ++i) {
        const uint8_t *low = half + (n/2 - 1 - i)*width;
        if (type == AV_TX_DOUBLE_MDCT) {
            uint64_t bits;
            memcpy(&bits, low, sizeof(bits));
            bits ^= UINT64_C(1) << 63;
            memcpy(output + i*width, &bits, sizeof(bits));
        } else {
            uint32_t bits;
            memcpy(&bits, low, sizeof(bits));
            bits = type == AV_TX_INT32_MDCT ? 0u - bits : bits ^ (UINT32_C(1) << 31);
            memcpy(output + i*width, &bits, sizeof(bits));
        }
        memcpy(output + (2*n - 1 - i)*width, half + (n/2 + i)*width, width);
    }
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    const enum AVTXType type = atoi(argv[1]);
    const int n = atoi(argv[2]), step = atoi(argv[3]), reference = atoi(argv[5]);
    const size_t width = type == AV_TX_DOUBLE_MDCT ? 8 : 4, bytes = 2*n*width;
    if (atoi(argv[4]) == 0) av_force_cpu_flags(0);
    AVTXContext *ctx = NULL;
    av_tx_fn run = NULL;
    if (av_tx_init(&ctx, &run, type, 1, n, NULL, AV_TX_FULL_IMDCT) < 0) return 12;
    const size_t alignment = av_cpu_max_align();
    const size_t capacity = (bytes + alignment - 1) / alignment * alignment;
    uint8_t *output = sws_test_guarded_end(capacity);
    uint8_t *input = av_malloc((n*step + 32)*width);
    if (!input) return 2;
    memset(output, 0xd9, capacity);
    for (size_t i = 0; i < bytes; ++i) output[i] = i*73 + 17;
    for (int i = 0; i < n*step + 32; ++i) {
        int sample = (17*i + 9*n) % 87 - 40;
        if (type == AV_TX_FLOAT_MDCT) ((float *)input)[i] = sample / 64.0f;
        else if (type == AV_TX_DOUBLE_MDCT) ((double *)input)[i] = sample / 64.0;
        else ((int32_t *)input)[i] = sample*32768;
    }
    if (reference) {
        /* Read the original selected half transform before testing its wrapper.
         * An independently initialized half context can select another kernel. */
        uint8_t *half = av_malloc((n + 32)*width);
        if (!half) return 2;
        memcpy(half, output + (n/2)*width, n*width);
        ctx->fn[0](&ctx->sub[0], half, input, step*width);
        reflect(output, half, type, n, width);
        av_free(half);
    } else {
        run(ctx, output, input, step*width);
    }
    for (size_t i = bytes; i < capacity; ++i)
        if (output[i] != 0xd9) return 4;
    av_tx_uninit(&ctx);
    av_free(input);
    return fwrite(output, 1, bytes, stdout) == bytes ? 0 : 5;
}
