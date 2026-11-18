/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_rdft.h"

bool VIVE_TX_ROOT(vive_rdft_child)(uint64_t handle, uint64_t count, uint64_t inverse,
                                   uint64_t flags, uint64_t scale, uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)handle;
#if defined(TX_DOUBLE)
    SCALE_TYPE gain = av_int2double(scale);
#else
    SCALE_TYPE gain = av_int2float(scale);
#endif
    s->scale_d = gain;
    s->scale_f = s->scale_d;
    *status = (int64_t)ff_tx_init_subtx(s, TX_TYPE(FFT), flags, NULL, count, inverse, &gain);
    return true;
}

bool VIVE_TX_ROOT(vive_rdft_tablemem)(uint64_t handle, uint64_t bytes, uint64_t count,
                                      uint64_t inverse, uint64_t real, uint64_t scale,
                                      uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)handle;
    s->exp = av_mallocz(bytes);
    if (!s->exp) {
        *status = (int64_t)AVERROR(ENOMEM);
        return true;
    }
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_rdft_table)((uint8_t *)s->exp, bytes, count,
                                                  inverse, real, scale, HAVE_BIGENDIAN));
    *status = 0;
    return true;
}

static av_cold int TX_NAME(ff_tx_rdft_init)(AVTXContext *s, const FFTXCodelet *cd,
                         uint64_t flags, FFTXCodeletOptions *opts, int len, int inv, const void *scale)
{
    uint64_t status;
#if defined(TX_DOUBLE)
    uint64_t bits = av_double2int(*(const SCALE_TYPE *)scale);
#else
    uint64_t bits = av_float2int(*(const SCALE_TYPE *)scale);
#endif
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_rdft_init)((uintptr_t)s, len, inv, flags, bits, &status));
    return (int)status;
}

static void vive_rdft_transform(AVTXContext *s, void *dst, void *src, int inv, int mode, int mod2)
{
    size_t n = s->len, width = sizeof(TXSample);
    size_t factors = (8 + 2 * ((n + 3) / 4)) * sizeof(TXComplex);
    /* A two-point real/imaginary-only packed line reads the spare input
       complex after the sole FFT result before overwriting the half spectrum. */
    size_t samples = mode ? n + (mode == 1) : n + 2;
    if (mod2 && n == 2) samples = 4;
    uint8_t *data = inv ? src : dst;
    if (!inv) s->fn[0](&s->sub[0], dst, src, sizeof(TXComplex));
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_rdft)((const uint8_t *)s->exp, factors, data,
            samples * width, n, inv, mode, mod2, HAVE_BIGENDIAN));
    if (inv) s->fn[0](&s->sub[0], dst, src, sizeof(TXComplex));
}

#define VIVE_RDFT_FN(name, inverse, mode, mod2) \
 static void TX_NAME(ff_tx_rdft_##name)(AVTXContext *s, void *dst, void *src, ptrdiff_t stride) \
 { vive_rdft_transform(s, dst, src, inverse, mode, mod2); }
VIVE_RDFT_FN(r2c, 0, 0, 0)
VIVE_RDFT_FN(c2r, 1, 0, 0)
VIVE_RDFT_FN(r2r, 0, 1, 0)
VIVE_RDFT_FN(r2r_mod2, 0, 1, 1)
VIVE_RDFT_FN(r2i, 0, 2, 0)
VIVE_RDFT_FN(r2i_mod2, 0, 2, 1)
#undef VIVE_RDFT_FN
