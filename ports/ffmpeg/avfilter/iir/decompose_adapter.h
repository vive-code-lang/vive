/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "decompose_api.h"
#include "libavutil/intfloat.h"

typedef struct IirDesign {
    AVFilterContext *ctx;
    IIRChannel *channel;
} IirDesign;

bool vai_root_report(uint64_t raw, uint64_t event, uint64_t left, uint64_t right)
{
    IirDesign *d = (IirDesign *)(uintptr_t)raw;
    switch (event) {
    case 0:
        av_log(d->ctx, AV_LOG_ERROR, "coefs: %f of z^%d is not real; poles/zeros are not complex conjugates.\n",
               av_int2double(left), (int)right);
        break;
    case 1:
    case 2:
        av_log(d->ctx, AV_LOG_VERBOSE, "%s is %d.%d\n",
               event == 1 ? "outmost_pole" : "nearest_zero", (int)left, (int)right);
        break;
    case 3:
        av_log(d->ctx, AV_LOG_VERBOSE, "factor=%f\n", av_int2double(left));
        break;
    case 4: {
        const BiquadContext *b = &d->channel->biquads[left];
        av_log(d->ctx, AV_LOG_VERBOSE, "a=%f %f %f:b=%f %f %f\n",
               b->a[0], b->a[1], b->a[2], b->b[0], b->b[1], b->b[2]);
        break;
    }
    }
    return true;
}

static bool normalize_coeffs(AVFilterContext *ctx, int ch)
{
    AudioIIRContext *s = ctx->priv;
    IIRChannel *c = &s->iir[ch];
    return vive_iir_normalize((const uint8_t *)c->ab[0], (size_t)c->nb_ab[0] * sizeof(double),
                              (uint8_t *)c->ab[1], (size_t)c->nb_ab[1] * sizeof(double),
                              s->normalize, HAVE_BIGENDIAN);
}

static int convert_zp2tf(AVFilterContext *ctx, int channels)
{
    AudioIIRContext *s = ctx->priv;
    for (int ch = 0; ch < channels; ch++) {
        IirDesign design = { ctx, &s->iir[ch] };
        IIRChannel *c = design.channel;
        const size_t np = c->nb_ab[0], nz = c->nb_ab[1];
        const size_t pair = 2 * sizeof(double);
        uint8_t *table = av_calloc(np + nz + 2, pair);
        uint64_t invalid;
        if (!table)
            return AVERROR(ENOMEM);
        bool ok = vive_iir_transfer((uint8_t *)c->ab[0], np * pair, (uint8_t *)c->ab[1], nz * pair,
                                    table, (np + 1) * pair, table + (np + 1) * pair, (nz + 1) * pair,
                                    np, nz, s->normalize, (uintptr_t)&design, HAVE_BIGENDIAN, &invalid);
        av_free(table);
        if (!ok || invalid)
            return ok ? AVERROR(EINVAL) : AVERROR_BUG;
        c->nb_ab[0]++;
        c->nb_ab[1]++;
    }
    return 0;
}

static size_t iir_bank_size(const IIRChannel *c)
{
    return ((size_t)FFMAX(c->nb_ab[0], c->nb_ab[1]) + 1) / 2;
}

static int decompose_zp2biquads(AVFilterContext *ctx, int channels)
{
    AudioIIRContext *s = ctx->priv;
    for (int ch = 0; ch < channels; ch++) {
        IirDesign design = { ctx, &s->iir[ch] };
        IIRChannel *c = design.channel;
        size_t count = iir_bank_size(c);
        double roots[4], polynomial[6];
        uint64_t invalid;
        c->biquads = av_calloc(count, sizeof(*c->biquads));
        if (!c->biquads)
            return AVERROR(ENOMEM);
        bool ok = vive_iir_sections((uint8_t *)c->ab[0], (size_t)c->nb_ab[0] * 2 * sizeof(double),
                                    (uint8_t *)c->ab[1], (size_t)c->nb_ab[1] * 2 * sizeof(double),
                                    (uint8_t *)c->biquads, count * sizeof(*c->biquads),
                                    (uint8_t *)roots, sizeof(roots), (uint8_t *)polynomial, sizeof(polynomial),
                                    av_double2int(c->g), s->normalize, (uintptr_t)&design, HAVE_BIGENDIAN, &invalid);
        if (!ok || invalid)
            return ok ? AVERROR(EINVAL) : AVERROR_BUG;
    }
    return 0;
}

static int convert_serial2parallel(AVFilterContext *ctx, int channels)
{
    AudioIIRContext *s = ctx->priv;
    for (int ch = 0; ch < channels; ch++) {
        IIRChannel *c = &s->iir[ch];
        const size_t count = iir_bank_size(c), n = 2 * count;
        const size_t row = (n + 1) * sizeof(double);
        uint8_t *work = av_calloc(n + 1, 3 * sizeof(double));
        uint8_t *matrix = av_calloc(n, n * 2 * sizeof(double));
        uint64_t fir;
        if (!work || !matrix) {
            av_free(work);
            av_free(matrix);
            return AVERROR(ENOMEM);
        }
        const size_t square = n * n * sizeof(double);
        bool ok = vive_iir_parallel((uint8_t *)c->biquads, count * sizeof(*c->biquads),
                                    work, row, work + row, row, work + 2 * row, row,
                                    matrix, square, matrix + square, square, HAVE_BIGENDIAN, &fir);
        av_free(work);
        av_free(matrix);
        if (!ok)
            return AVERROR_BUG;
        c->fir = av_int2double(fir);
    }
    return 0;
}
