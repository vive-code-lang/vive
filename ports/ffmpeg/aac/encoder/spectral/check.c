/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the registered FFmpeg quantizer, including early exits that leave
 * its optional outputs untouched. Compare complete traces from two products. */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/aacenc.h"
#include "libavcodec/aacenc_quantization.h"
#include "libavcodec/aactab.h"
#include "libavcodec/put_bits.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

int main(void)
{
    AACEncContext *s = av_mallocz(sizeof(*s));
    float *in = av_malloc_array(128, sizeof(float));
    float *scaled = av_malloc_array(128, sizeof(float));
    float *out = av_malloc_array(128, sizeof(float));
    static const int scales[] = { 32, 80, 104, 140, 180 };
    unsigned rnd = 17;
    if (!s || !in || !scaled || !out)
        return 2;
    ff_aac_float_common_init();
    ff_aacenc_dsp_init(&s->aacdsp);
    for (int cb = 0; cb < 16; cb++) {
        if (cb == RESERVED_BT)
            continue;
        for (unsigned k = 0; k < sizeof(scales) / sizeof(*scales); k++) {
            int sf = scales[k];
            float iq = ff_aac_pow2sf_tab[POW_SF2_ZERO + sf - SCALE_ONE_POS + SCALE_DIV_512];
            for (int mode = 0; mode < 32; mode++) {
                int n = mode & 1 ? FF_ARRAY_ELEMS(s->qcoefs) : 16;
                int bits = -123;
                float energy = -123.0f, lambda = mode & 2 ? 1.75f : 0.0f;
                float limit = mode & 4 ? 25.25f : INFINITY;
                uint8_t data[1024] = { 0 };
                PutBitContext pb;
                init_put_bits(&pb, data, sizeof(data));
                for (int i = 0; i < n; i++) {
                    rnd = rnd * 1664525u + 1013904223u;
                    float mag = (rnd >> 12) / 1048576.0f;
                    mag = i % 4 ? mag * mag * 15.75f : mag * 180000.0f;
                    if (i % 11 == 0)
                        mag = 0;
                    if (i % 17 == 3)
                        mag = nextafterf(165140.0f, i & 1 ? FLT_MAX : 0);
                    in[i] = (rnd & 1 ? mag : -mag) * iq;
                    out[i] = -481.25f;
                }
                s->aacdsp.abs_pow34(scaled, in, n);
                float cost = ff_quantize_and_encode_band_cost(s, mode & 8 ? &pb : NULL,
                            in, out, mode & 16 ? scaled : NULL, n, sf, cb, lambda, limit, &bits, &energy);
                unsigned count = put_bits_count(&pb);
                flush_put_bits(&pb);
                printf("%d/%d/%d %08x %d %08x %u ", cb, sf, mode, av_float2int(cost), bits,
                       av_float2int(energy), count);
                for (int i = 0; i < n; i++)
                    printf("%08x", av_float2int(out[i]));
                putchar(' ');
                for (unsigned i = 0; i < (count + 7) / 8; i++)
                    printf("%02x", data[i]);
                putchar('\n');
            }
        }
    }
    av_free(out);
    av_free(scaled);
    av_free(in);
    av_free(s);
    return ferror(stdout);
}
