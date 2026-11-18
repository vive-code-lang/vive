/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg firequalizer, Copyright (c) 2016 Muhammad Faiz. */
#ifndef VIVE_FIREQ_DESIGN_H
#define VIVE_FIREQ_DESIGN_H
#include "fireq_design_api.h"
#include "libavutil/intfloat.h"

typedef struct FireqDesign {
    AVFilterContext *ctx;
    FIREqualizerContext *s;
    const char *gain, *entries;
    AVExpr *expr;
    FILE *fp;
    double vars[VAR_NB];
} FireqDesign;

static FireqDesign *fqd(uint64_t h) { return (FireqDesign *)(uintptr_t)h; }

bool fqd_reset_entries(uint64_t h)
{
    fqd(h)->s->nb_gain_entry = fqd(h)->s->gain_entry_err = 0;
    return true;
}
bool fqd_eval_entries(uint64_t h, uint64_t *status, uint64_t *error)
{
    FireqDesign *d = fqd(h);
    const char *names[] = { "entry", NULL };
    double (*functions[])(void *, double, double) = { entry_func, NULL };
    double result = 0;
    *status = av_expr_parse_and_eval(&result, d->entries, NULL, NULL, NULL, NULL,
                                     names, functions, d->ctx, 0, d->ctx);
    *error = d->s->gain_entry_err;
    return true;
}
bool fqd_parse_gain(uint64_t h, uint64_t *status)
{
    FireqDesign *d = fqd(h);
    const char *names[] = { "gain_interpolate", "cubic_interpolate", NULL };
    double (*functions[])(void *, double) = { gain_interpolate_func, cubic_interpolate_func, NULL };
    *status = av_expr_parse(&d->expr, d->gain, var_names, names, functions, NULL, NULL, 0, d->ctx);
    return true;
}
bool fqd_open_dump(uint64_t h, uint64_t *opened)
{
    FireqDesign *d = fqd(h);
    d->fp = avpriv_fopen_utf8(d->s->dumpfile, "w");
    *opened = !!d->fp;
    return true;
}
bool fqd_report(uint64_t h, uint64_t event)
{
    FireqDesign *d = fqd(h);
    switch (event) {
    case 0: av_log(d->ctx, AV_LOG_DEBUG, "nb_gain_entry = %d.\n", d->s->nb_gain_entry); break;
    case 1: av_log(d->ctx, AV_LOG_WARNING, "dumping failed.\n"); break;
    case 2: av_log(d->ctx, AV_LOG_ERROR, "filter kernel contains nan or infinity.\n"); break;
    }
    return true;
}
bool fqd_eval_gain(uint64_t h, uint64_t freq, uint64_t *result)
{
    FireqDesign *d = fqd(h);
    d->vars[VAR_F] = av_int2double(freq);
    *result = av_double2int(av_expr_eval(d->expr, d->vars, d->ctx));
    return true;
}
bool fqd_transform(uint64_t h, uint64_t kind, uint8_t *in, size_t ilen,
                   uint8_t *out, size_t olen)
{
    FIREqualizerContext *s = fqd(h)->s;
    switch (kind) {
    case 0: s->analysis_irdft_fn(s->analysis_irdft, out, in, sizeof(AVComplexFloat)); break;
    case 1: s->rdft_fn(s->rdft, out, in, sizeof(float)); break;
    case 2: s->cepstrum_rdft_fn(s->cepstrum_rdft, out, in, sizeof(float)); break;
    case 3: s->cepstrum_irdft_fn(s->cepstrum_irdft, out, in, sizeof(AVComplexFloat)); break;
    case 4: s->analysis_rdft_fn(s->analysis_rdft, out, in, sizeof(float)); break;
    }
    return true;
}
bool fqd_min_phase(uint64_t h, uint8_t *impulse, size_t ibytes, uint8_t *analysis, size_t abytes)
{
    FIREqualizerContext *s = fqd(h)->s;
    size_t c = s->cepstrum_len;
    return vive_fireq_minimum(impulse, ibytes, analysis, abytes,
                              (uint8_t *)s->cepstrum_buf, c * sizeof(float),
                              (uint8_t *)s->cepstrum_tbuf, (c + 2) * sizeof(float),
                              h, s->rdft_len, s->fir_len, c, !!s->dumpfile, HAVE_BIGENDIAN);
}
bool fqd_heading(uint64_t h, uint64_t channel, uint64_t kind)
{
    FILE *fp = fqd(h)->fp;
    switch (kind) {
    case 0: fprintf(fp, "\n\n"); break;
    case 1: fprintf(fp, "# time[%d] (time amplitude)\n", (int)channel); break;
    case 2: fprintf(fp, "\n\n# freq[%d] (frequency desired_gain actual_gain)\n", (int)channel); break;
    }
    return true;
}
bool fqd_time_row(uint64_t h, uint64_t time, uint64_t value)
{
    fprintf(fqd(h)->fp, "%15.10f %15.10f\n", av_int2double(time), av_int2double(value));
    return true;
}
bool fqd_frequency_row(uint64_t h, uint64_t frequency, uint64_t desired, uint64_t actual)
{
    fprintf(fqd(h)->fp, "%17.10f %17.10f %17.10f\n",
            av_int2double(frequency), av_int2double(desired), av_int2double(actual));
    return true;
}

static void dump_fir(AVFilterContext *ctx, FILE *fp, int ch)
{
    FIREqualizerContext *s = ctx->priv;
    FireqDesign d = { .ctx = ctx, .s = s, .fp = fp };
    size_t bytes = (s->analysis_rdft_len + 2) * sizeof(float);
    av_assert0(vive_fireq_dump((uint8_t *)s->analysis_buf, bytes,
                               (uint8_t *)s->analysis_tbuf, bytes,
                               (const uint8_t *)s->dump_buf, bytes,
                               (uintptr_t)&d, ch, ctx->inputs[0]->sample_rate, s->analysis_rdft_len,
                               s->rdft_len, s->fir_len, s->dumpscale, s->min_phase, s->zero_phase, HAVE_BIGENDIAN));
}
bool fqd_dump(uint64_t h, uint64_t ch)
{
    dump_fir(fqd(h)->ctx, fqd(h)->fp, ch);
    return true;
}
bool fqd_response(uint64_t h, uint64_t ch, uint64_t *invalid)
{
    FireqDesign *d = fqd(h);
    FIREqualizerContext *s = d->s;
    AVFilterLink *in = d->ctx->inputs[0];
    size_t n = s->rdft_len, width = (s->analysis_rdft_len + 2) * sizeof(float);
    d->vars[VAR_CH] = ch;
    d->vars[VAR_CHID] = av_channel_layout_channel_from_index(&in->ch_layout, ch);
    return vive_fireq_response((uint8_t *)s->analysis_buf, width,
                               (uint8_t *)s->analysis_tbuf, width,
                               (uint8_t *)s->kernel_tmp_tbuf, n * sizeof(float),
                               (uint8_t *)(s->kernel_tmp_buf + ch * 2 * n), 2 * n * sizeof(float),
                               (uint8_t *)s->dump_buf, s->dump_buf ? width : 0,
                               h, in->sample_rate, s->analysis_rdft_len, n, s->fir_len,
                               s->wfunc, s->scale, s->min_phase, HAVE_BIGENDIAN, invalid);
}
bool fqd_publish(uint64_t h, uint64_t count)
{
    FIREqualizerContext *s = fqd(h)->s;
    size_t bytes = count * (2 * s->rdft_len) * sizeof(float);
    return vive_fireq_publish((const uint8_t *)s->kernel_tmp_buf, bytes, (uint8_t *)s->kernel_buf, bytes);
}
static int generate_kernel(AVFilterContext *ctx, const char *gain, const char *gain_entry)
{
    FIREqualizerContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    FireqDesign d = { .ctx = ctx, .s = s, .gain = gain, .entries = gain_entry };
    uint64_t status;
    d.vars[VAR_SR] = in->sample_rate;
    d.vars[VAR_CHS] = in->ch_layout.nb_channels;
    d.vars[VAR_CHLAYOUT] = in->ch_layout.order == AV_CHANNEL_ORDER_NATIVE ? in->ch_layout.u.mask : 0;
    bool ok = vive_fireq_generate((uintptr_t)&d, in->ch_layout.nb_channels, s->multi,
                                  !!gain_entry, !!s->dumpfile, s->dump_buf && s->analysis_rdft, &status);
    av_expr_free(d.expr);
    if (d.fp) fclose(d.fp);
    return ok ? (int)status : AVERROR_BUG;
}
#endif
