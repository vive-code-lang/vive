/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include "config.h"
#include "libavcodec/aacencdsp.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

int main(void)
{
    AACEncDSPContext dsp;
    float *in = av_malloc_array(1024, sizeof(*in)), *power = av_malloc_array(1024, sizeof(*power));
    float *scaled = av_malloc_array(1024, sizeof(*scaled));
    int *out = av_malloc_array(1024, sizeof(*out));
    unsigned seed = 1773;
    const float gains[] = { .25f, 1.0f, 16.0f, 301.75f };
    if (!in || !power || !out || !scaled)
        return 2;
    ff_aacenc_dsp_init(&dsp);
    for (int n = 4; n <= 1024; n *= 2) {
        for (int i = 0; i < n; i++) {
            seed = seed * 1664525u + 1013904223u;
            in[i] = ldexpf((float)(seed >> 8) / 16777216.0f,
                           (int)(i % 100) - 50) * (i & 1 ? -1.0f : 1.0f);
            if (i % 37 == 0)
                in[i] = i & 1 ? -0.0f : 0.0f;
        }
        dsp.abs_pow34(power, in, n);
        printf("pow34/%d ", n);
        for (int i = 0; i < n; i++)
            printf("%08x", av_float2int(power[i]));
        putchar('\n');
        for (unsigned k = 0; k < sizeof(gains) / sizeof(*gains); k++)
            for (int rounding = 0; rounding <= 1; rounding++)
                for (int maxval = 1; maxval <= 16; maxval *= 2)
                    for (int sign = 0; sign <= 1; sign++) {
                        float round = rounding ? 0.1054f : 0.4054f, q = gains[k];
                        for (int i = 0; i < n; i++) {
                            float boundary = ((i % 28) - 8 - round) / q;
                            scaled[i] = i % 3 ? nextafterf(boundary, i % 3 == 1 ? FLT_MAX : -FLT_MAX) : power[i];
                            if (!in[i])
                                scaled[i] = 0;
                        }
                        dsp.quant_bands(out, in, scaled, n, sign, maxval, q, round);
                        printf("quant/%d/%u/%d/%d/%d ", n, k, rounding, maxval, sign);
                        for (int i = 0; i < n; i++)
                            printf("%08x", (unsigned)out[i]);
                        putchar('\n');
                    }
    }
    av_free(in);
    av_free(power);
    av_free(out);
    av_free(scaled);
    return ferror(stdout);
}
