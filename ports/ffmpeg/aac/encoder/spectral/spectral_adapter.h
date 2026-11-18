/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "spectral_abi.h"

bool ff_vive_aacs_cbrt(uint64_t value, uint64_t *root)
{
    *root = av_float2int(cbrtf(av_int2float(value)));
    return true;
}
bool ff_vive_aacs_put(uint64_t writer, uint64_t bits, uint64_t value)
{
    put_bits((PutBitContext *)(uintptr_t)writer, bits, value);
    return true;
}

static float encode_spectral_band(AACEncContext *s, PutBitContext *pb, const float *in,
                                  float *out, const float *scaled, int size, int sf, int cb,
                                  float lambda, float uplim, int rtz, int *bits, float *energy)
{
    uint64_t dim, indexed, radix, cost, nbits = 0, power = 0, complete = 1;
    size_t bytes = size * sizeof(float);
    av_assert0(cb != RESERVED_BT && vive_aacs_geometry(cb, &dim, &indexed, &radix));
    if (!dim) {
        av_assert0(vive_aacs_zero((const uint8_t *)in, bytes, (uint8_t *)out, out ? bytes : 0,
                                  size, av_float2int(lambda), HAVE_BIGENDIAN, &cost));
    } else {
        const int scale = POW_SF2_ZERO - sf + SCALE_ONE_POS - SCALE_DIV_512;
        float q = ff_aac_pow2sf_tab[scale], q34 = ff_aac_pow34sf_tab[scale];
        float iq = ff_aac_pow2sf_tab[POW_SF2_ZERO + sf - SCALE_ONE_POS + SCALE_DIV_512];
        float rounding = rtz && cb == ESC_BT ? ROUND_TO_ZERO : ROUND_STANDARD;
        size_t entries = radix * radix;
        if (dim == 4)
            entries *= entries;
        if (!scaled) {
            s->aacdsp.abs_pow34(s->scoefs, in, size);
            scaled = s->scoefs;
        }
        s->aacdsp.quant_bands(s->qcoefs, in, scaled, size, indexed, aac_cb_maxval[cb], q34, rounding);
        av_assert0(vive_aacs_spectral((uintptr_t)pb, size, cb, av_float2int(lambda), av_float2int(uplim),
                       av_float2int(q), av_float2int(iq), av_float2int(rounding), !!pb, HAVE_BIGENDIAN,
                       dim, indexed, radix, (const uint8_t *)in, bytes,
                       (const uint8_t *)s->qcoefs, size * sizeof(*s->qcoefs),
                       ff_aac_spectral_bits[cb - 1], entries,
                       (const uint8_t *)ff_aac_spectral_codes[cb - 1], entries * sizeof(uint16_t),
                       (const uint8_t *)ff_aac_codebook_vectors[cb - 1], entries * dim * sizeof(float),
                       (uint8_t *)out, out ? bytes : 0, &cost, &nbits, &power, &complete));
    }
    if (complete) {
        if (bits)
            *bits = nbits;
        if (energy)
            *energy = av_int2float(power);
    }
    return av_int2float(cost);
}

float ff_quantize_and_encode_band_cost(AACEncContext *s, PutBitContext *pb, const float *in,
                                       float *out, const float *scaled, int size, int sf, int cb,
                                       const float lambda, const float uplim, int *bits, float *energy)
{
    return encode_spectral_band(s, pb, in, out, scaled, size, sf, cb, lambda, uplim, 0, bits, energy);
}

static void quantize_and_encode_band(AACEncContext *s, PutBitContext *pb, const float *in, float *out,
                                     int size, int sf, int cb, const float lambda, int rtz)
{
    encode_spectral_band(s, pb, in, out, NULL, size, sf, cb, lambda, INFINITY, rtz, NULL, NULL);
}
