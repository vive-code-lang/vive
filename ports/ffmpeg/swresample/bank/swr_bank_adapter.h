/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libswresample/resample.c, Copyright 2004-2012 Michael Niedermayer.
 * The caller owns the context and av_malloc buffers throughout. */
#include "swr_bank_vive.h"

static int build_filter(ResampleContext *c, uint8_t *bank, int phases)
{
    uint64_t rows;
    double *tab, *sines;
    int ret = AVERROR(ENOMEM);
    if (!vive_swr_bank_rows(phases, &rows))
        return AVERROR_EXTERNAL;
    tab = av_malloc_array(c->filter_length + 1, sizeof(*tab));
    sines = av_malloc_array(rows, sizeof(*sines));
    if (tab && sines) {
        size_t bank_size = (size_t)(phases + 1) * c->filter_alloc * c->felem_size;
        ret = vive_swr_bank_build(bank, bank_size,
                                  (uint8_t *)tab, (size_t)(c->filter_length + 1) * sizeof(*tab),
                                  (uint8_t *)sines, (size_t)rows * sizeof(*sines),
                                  vswr_double_bits(c->factor), vswr_double_bits(c->kaiser_beta),
                                  c->filter_length, c->filter_alloc, phases, rows,
                                  1U << c->filter_shift, c->format, c->felem_size, HAVE_BIGENDIAN,
                                  c->filter_type, vswr_bank_contracts()) ? 0 : AVERROR_EXTERNAL;
    }
    av_free(tab);
    av_free(sines);
    return ret;
}

static ResampleContext *resample_init(ResampleContext *c, int out_rate, int in_rate,
                                      int filter_size, int phase_shift, int linear,
                                      double cutoff, enum AVSampleFormat format,
                                      enum SwrFilterType filter_type, double beta,
                                      double precision, int cheby, int exact_rational)
{
    uint64_t factor, taps, stride, phases, compensation, unit, shift, same = 0;
    uint64_t src, dst, quotient, remainder, index;
    if (!vive_swr_bank_plan(in_rate, out_rate, filter_size, phase_shift, exact_rational,
                            vswr_double_bits(cutoff), format, &factor, &taps, &stride,
                            &phases, &compensation, &unit, &shift)) {
        av_log(NULL, AV_LOG_ERROR, "Filter length too large\n");
        goto error;
    }
    if (c && !vive_swr_bank_same(c->phase_count, phases, c->linear, linear,
                                 vswr_double_bits(c->factor), factor, c->filter_length, taps,
                                 c->format, format, c->filter_type, filter_type,
                                 vswr_double_bits(c->kaiser_beta), vswr_double_bits(beta), &same))
        goto error;
    if (!same) {
        resample_free(&c);
        c = av_mallocz(sizeof(*c));
        if (!c)
            return NULL;
        c->filter_bank = av_calloc(stride, (phases + 1) * unit);
        if (!c->filter_bank)
            goto error;
        c->format = format;
        c->filter_shift = shift;
        c->felem_size = unit;
        c->phase_count = phases;
        c->linear = linear;
        c->factor = vswr_as_double(factor);
        c->filter_length = taps;
        c->filter_alloc = stride;
        c->filter_type = filter_type;
        c->kaiser_beta = beta;
        c->phase_count_compensation = compensation;
        if (build_filter(c, c->filter_bank, phases) < 0)
            goto error;
    }
    if (!vive_swr_bank_clock(in_rate, out_rate, phases, taps, &src, &dst, &quotient, &remainder, &index))
        goto error;
    c->compensation_distance = 0;
    c->src_incr = src;
    c->ideal_dst_incr = c->dst_incr = dst;
    c->dst_incr_div = quotient;
    c->dst_incr_mod = remainder;
    c->index = (int)index;
    c->frac = 0;
    swri_resample_dsp_init(c);
    return c;
error:
    resample_free(&c);
    return NULL;
}

static int rebuild_filter_bank_with_compensation(ResampleContext *c)
{
    int phases = c->phase_count_compensation;
    uint64_t src, dst, quotient, remainder, index;
    uint8_t *bank;
    int ret;
    if (phases == c->phase_count)
        return 0;
    av_assert0(!c->frac && !c->dst_incr_mod);
    bank = av_calloc(c->filter_alloc, (size_t)(phases + 1) * c->felem_size);
    if (!bank)
        return AVERROR(ENOMEM);
    ret = build_filter(c, bank, phases);
    if (ret < 0)
        goto fail;
    if (!vive_swr_bank_expand(c->src_incr, c->dst_incr, c->index, c->phase_count, phases,
                              &src, &dst, &quotient, &remainder, &index)) {
        ret = AVERROR(EINVAL);
        goto fail;
    }
    c->src_incr = src;
    c->ideal_dst_incr = c->dst_incr = dst;
    c->dst_incr_div = quotient;
    c->dst_incr_mod = remainder;
    c->index = (int)index;
    c->phase_count = phases;
    av_freep(&c->filter_bank);
    c->filter_bank = bank;
    return 0;
fail:
    av_free(bank);
    return ret;
}
