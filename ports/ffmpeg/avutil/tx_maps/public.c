/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx.h"

static void emit(const void *data, size_t bytes)
{
    if (fwrite(data, 1, bytes, stdout) != bytes) exit(2);
}

static void transform(int type, int n, int inv, unsigned flags)
{
    const int kind = type < 6 ? type % 2 : 2 + (type - 6) / 3;
    const int precision = type < 6 ? type / 2 : (type - 6) % 3;
    const size_t width = precision == 1 ? sizeof(double) : sizeof(float);
    /* The AVTX API explicitly excludes odd-length MDCTs. */
    if (kind == 1 && (n & 1)) return;
    /* FFmpeg 8.1.1's x86 float full inverse gives an aligned FFT a
       misaligned interior pointer for these lengths. The independent MDCT
       output tests exercise the checked fix. Keep this a planner comparison. */
    if (type == AV_TX_FLOAT_MDCT && inv && flags == AV_TX_FULL_IMDCT &&
        ((n / 2) * width) % av_cpu_max_align()) return;
    const size_t cells = 4*n + 32;
    const double dscale = 0.75;
    const float fscale = 0.75f;
    const void *scale = precision == 1 ? (const void *)&dscale : (const void *)&fscale;
    AVTXContext *ctx = NULL;
    av_tx_fn call = NULL;
    int result = av_tx_init(&ctx, &call, type, inv, n, kind ? scale : NULL, flags);
    int head[] = { type, n, inv, (int)flags, result };
    emit(head, sizeof(head));
    if (result < 0) return;

    void *input = av_malloc(cells*width);
    void *output = flags & AV_TX_INPLACE ? input : av_malloc(cells*width);
    if (!input || !output) exit(3);
    for (size_t i=0;i<cells;i++) {
        int32_t sample = (int32_t)((i*17 + i*i*5 + n) % 101) - 50;
        if (precision == 0) ((float *)input)[i] = sample / 128.0f;
        else if (precision == 1) ((double *)input)[i] = sample / 128.0;
        else ((int32_t *)input)[i] = sample * 1048576;
    }
    if (output != input) memset(output, 0, cells*width);
    size_t stride = width * ((!kind || (kind == 2 && inv)) ? 2 : 1);
    call(ctx, output, input, stride);
    emit(output, cells*width);
    if (output != input) {
        emit(input, cells*width);
        av_free(output);
    }
    av_free(input);
    av_tx_uninit(&ctx);
    if (ctx) exit(4);
}

int main(void)
{
    const int lengths[] = {4,5,6,7,8,9,12,15,16,21,24,27,30,32,35,45,60,64,75,96,105,120,128,180,240,251,256,512};
    const unsigned styles[] = {0, AV_TX_INPLACE, AV_TX_UNALIGNED};
    for (int cpu=0;cpu<2;cpu++) {
        av_force_cpu_flags(cpu ? -1 : 0);
        for (int type=0;type<AV_TX_NB;type++)
            for (unsigned i=0;i<sizeof(lengths)/sizeof(*lengths);i++)
                for (int inv=0;inv<2;inv++) {
                    for (unsigned j=0;j<sizeof(styles)/sizeof(*styles);j++) transform(type,lengths[i],inv,styles[j]);
                    if ((type==AV_TX_FLOAT_MDCT || type==AV_TX_DOUBLE_MDCT || type==AV_TX_INT32_MDCT) && inv)
                        transform(type,lengths[i],inv,AV_TX_FULL_IMDCT);
                    if (type>=AV_TX_FLOAT_RDFT && type<=AV_TX_INT32_RDFT && !inv) {
                        transform(type,lengths[i],inv,AV_TX_REAL_TO_REAL);
                        transform(type,lengths[i],inv,AV_TX_REAL_TO_IMAGINARY);
                    }
                }
    }
    return 0;
}
