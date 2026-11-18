/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Replay all scalar sample types through the public FFT selector. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/tx.h"

static const enum AVTXType types[] = { AV_TX_FLOAT_FFT, AV_TX_DOUBLE_FFT, AV_TX_INT32_FFT };
static const int lengths[] = {
    2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 25, 27, 30, 32,
    35, 45, 49, 63, 64, 70, 72, 75, 77, 90, 96, 99, 119, 125, 128, 135, 169, 210, 255, 315, 1031,
};

static void fill(enum AVTXType type, void *data, int count, uint32_t *seed)
{
    for (int j = 0; j < 2 * count; ++j) {
        *seed = *seed * 1664525u + 1013904223u;
        int32_t value = (int32_t)*seed;
        if (type == AV_TX_INT32_FFT)
            ((int32_t *)data)[j] = value;
        else if (type == AV_TX_DOUBLE_FFT)
            ((double *)data)[j] = (double)value / 32791.0;
        else
            ((float *)data)[j] = (float)((double)value / 32791.0);
    }
}

static int observe(enum AVTXType type, int len, int inverse, int alias, int step, uint32_t *seed)
{
    size_t width = type == AV_TX_DOUBLE_FFT ? 16 : 8;
    size_t input_bytes = width * len, output_bytes = ((len - 1) * step + 1) * width;
    uint8_t *src = av_malloc(input_bytes), *dst = av_malloc(output_bytes);
    AVTXContext *context = NULL;
    av_tx_fn apply = NULL;
    const double dscale = 1.0;
    const float fscale = 1.0f;
    const void *scale = type == AV_TX_DOUBLE_FFT ? (const void *)&dscale : &fscale;
    if (!src || !dst)
        return 1;
    fill(type, src, len, seed);
    memset(dst, 0xa7, output_bytes);
    if (alias)
        memcpy(dst, src, input_bytes);
    int status = av_tx_init(&context, &apply, type, inverse, len, scale, alias ? AV_TX_INPLACE : 0);
    int32_t row[] = { type, len, inverse, alias, step, status, status ? 0 : (int)output_bytes };
    fwrite(row, sizeof(row), 1, stdout);
    if (!status) {
        apply(context, dst, alias ? dst : src, step * width);
        fwrite(dst, 1, output_bytes, stdout);
    }
    av_tx_uninit(&context);
    av_free(src);
    av_free(dst);
    return ferror(stdout);
}

int main(int argc, char **argv)
{
    uint32_t seed = 7;
    av_force_cpu_flags(argc > 1 ? -1 : 0);
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned k = 0; k < sizeof(types) / sizeof(*types); ++k)
        for (unsigned i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i)
            for (int inv = 0; inv != 2; ++inv)
                for (int alias = 0; alias != 2; ++alias)
                    for (int step = 1; step <= 3; step += 2) {
                        /* One direct DFT above the table-based cutoff per type. */
                        if (lengths[i] > 1024 && (inv || alias || step != 1))
                            continue;
                        if (observe(types[k], lengths[i], inv, alias, step, &seed))
                            return 1;
                    }
    return 0;
}
