/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg sinc source, copyright Rob Sykes and Paul B Mahol. */
#include "sinc_source.h"
#include "vive_fir_adapter.h"
#include "libavutil/intfloat.h"

VIVE_FIR_HOST(sincsrc)
VIVE_FIR_TABLE_SOURCE(sincsrc, sincsrc, SincContext, n, coeffs)

#define VSINC_UNARY(name, op) \
bool name(uint64_t in, uint64_t *bits) \
{ *bits = av_float2int(op(av_int2float(in))); return true; }
VSINC_UNARY(vsinc_logf, logf)
VSINC_UNARY(vsinc_sinf, sinf)
VSINC_UNARY(vsinc_sqrtf, sqrtf)
VSINC_UNARY(vsinc_ceilf, ceilf)
VSINC_UNARY(vsinc_expf, expf)
VSINC_UNARY(vsinc_exp, exp)
#undef VSINC_UNARY

bool vsinc_magnitude_log(uint64_t in, uint64_t *bits)
{
    float x = av_int2float(in);
    av_assert0(x >= 0);
    *bits = av_float2int(logf(x));
    return true;
}

bool vsinc_sincosf(uint64_t in, uint64_t *sine, uint64_t *cosine)
{
    float a = av_int2float(in);
    *cosine = av_float2int(cosf(a));
    *sine = av_float2int(sinf(a));
    return true;
}
bool vsinc_powf(uint64_t a, uint64_t b, uint64_t *bits)
{
    *bits = av_float2int(powf(av_int2float(a), av_int2float(b)));
    return true;
}
bool vsinc_atan2f(uint64_t a, uint64_t b, uint64_t *bits)
{
    *bits = av_float2int(atan2f(av_int2float(a), av_int2float(b)));
    return true;
}
bool vsinc_bessel(uint64_t in, uint64_t *bits)
{
    *bits = av_double2int(av_bessel_i0(av_int2double(in)));
    return true;
}
bool vsinc_transform(uint8_t *data, size_t bytes, uint64_t host, uint64_t inverse)
{
    SincContext *s = (SincContext *)(uintptr_t)host;
    if (inverse)
        s->itx_fn(s->itx, data, data, sizeof(AVComplexFloat));
    else
        s->tx_fn(s->tx, data, data, sizeof(float));
    return true;
}

typedef struct ViveSincTaps {
    float *data;
    uint64_t length, cutoff, beta;
} ViveSincTaps;

static int vsinc_convert(AVFilterContext *ctx, const ViveSincTaps *taps, float *work,
                         uint64_t size, uint64_t degrees, uint64_t *begin, uint64_t *length)
{
    SincContext *s = ctx->priv;
    float scale = 1.f;
    uint64_t post, peak, sum, highest, maximum, turns;
    int ret;

    av_tx_uninit(&s->tx);
    av_tx_uninit(&s->itx);
    ret = av_tx_init(&s->tx, &s->tx_fn, AV_TX_FLOAT_RDFT, 0, size, &scale, AV_TX_INPLACE);
    if (ret < 0)
        return ret;
    ret = av_tx_init(&s->itx, &s->itx_fn, AV_TX_FLOAT_RDFT, 1, size, &scale, AV_TX_INPLACE);
    if (ret < 0)
        return ret;

    if (!vive_sinc_phase((const uint8_t *)taps->data, taps->length * sizeof(float),
                         (uint8_t *)work, (size + 2) * sizeof(float),
                         (uint8_t *)(work + size + 2), (size / 2 + 1) * sizeof(float),
                         (uintptr_t)s, size, degrees, HAVE_BIGENDIAN, begin, length,
                         &post, &peak, &sum, &highest, &maximum, &turns))
        return AVERROR_BUG;
    av_log(ctx, AV_LOG_DEBUG, "%d nPI=%g peak-sum@%i=%g (val@%i=%g); len=%i post=%i (%g%%)\n",
           (int)size, av_int2float(turns) / M_PI, (int)peak, av_int2float(sum),
           (int)highest, av_int2float(maximum), (int)*length, (int)post,
           100.f - 100.f * (int)post / ((int)*length - 1));
    return 0;
}

static int config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    SincContext *s = ctx->priv;
    const uint64_t freq[] = { av_float2int(s->Fc0), av_float2int(s->Fc1) };
    const uint64_t transition[] = { av_float2int(s->tbw0), av_float2int(s->tbw1) };
    uint64_t beta = av_float2int(s->beta), degrees = av_float2int(s->phase);
    ViveSincTaps taps[2] = {0};
    uint64_t which, padded, workspace, reverse, length, begin = 0, mask = UINT64_MAX;
    const float *table;
    float *work = NULL;
    int ret = AVERROR_BUG;

    outlink->sample_rate = s->sample_rate;
    s->pts = 0;
    for (int i = 0; i < 2; i++) {
        uint64_t invalid;
        if (!vive_sinc_plan(s->sample_rate, freq[i], transition[i], s->num_taps[i],
                            av_float2int(s->att), beta, s->round, &taps[i].cutoff, &taps[i].beta,
                            &taps[i].length, &invalid))
            goto cleanup;
        if (invalid) {
            av_log(ctx, AV_LOG_ERROR, "filter frequency must be less than %d/2.\n", s->sample_rate);
            ret = AVERROR(EINVAL);
            goto cleanup;
        }
        beta = taps[i].beta;
    }
    s->beta = av_int2float(beta);
    for (int i = 0; i < 2; i++) {
        s->num_taps[i] = taps[i].length;
        if (!taps[i].length)
            continue;
        taps[i].data = av_calloc(taps[i].length, sizeof(float));
        if (!taps[i].data) {
            ret = AVERROR(ENOMEM);
            goto cleanup;
        }
        if (!vive_sinc_taps((uint8_t *)taps[i].data, taps[i].length * sizeof(float),
                            taps[i].cutoff, taps[i].beta, HAVE_BIGENDIAN))
            goto cleanup;
    }
    if (!vive_sinc_combine((uint8_t *)taps[0].data, taps[0].length * sizeof(float),
                           (uint8_t *)taps[1].data, taps[1].length * sizeof(float),
                           freq[0], freq[1], HAVE_BIGENDIAN, &which))
        goto cleanup;
    table = taps[which].data;
    length = taps[which].length;
    if (!vive_sinc_sizes(length, degrees, &padded, &workspace, &reverse))
        goto cleanup;
    if (workspace) {
        uint64_t unused;
        work = av_calloc(workspace + 2 + workspace / 2 + 1, sizeof(float));
        if (!work) {
            ret = AVERROR(ENOMEM);
            goto cleanup;
        }
        ret = vsinc_convert(ctx, &taps[which], work, workspace, degrees, &begin, &length);
        if (ret < 0)
            goto cleanup;
        ret = AVERROR_BUG;
        if (!vive_sinc_sizes(length, degrees, &padded, &unused, &reverse))
            goto cleanup;
        table = work;
        mask = workspace - 1;
    }
    s->n = padded;
    s->rdft_len = padded / 2;
    s->coeffs = av_calloc(padded, sizeof(float));
    if (!s->coeffs) {
        ret = AVERROR(ENOMEM);
        goto cleanup;
    }
    if (vive_sinc_extract((const uint8_t *)table, (workspace ? workspace : length) * sizeof(float),
                          (uint8_t *)s->coeffs, padded * sizeof(float),
                          begin, length, mask, reverse, HAVE_BIGENDIAN))
        ret = 0;
cleanup:
    av_free(taps[0].data);
    av_free(taps[1].data);
    av_free(work);
    av_tx_uninit(&s->tx);
    av_tx_uninit(&s->itx);
    return ret;
}
