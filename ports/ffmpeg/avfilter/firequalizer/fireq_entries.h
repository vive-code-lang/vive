/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQ_ENTRIES_H
#define VIVE_FIREQ_ENTRIES_H
#include "fireq_entries_api.h"
#include "libavutil/intfloat.h"

static double entry_func(void *p, double freq, double gain)
{
    AVFilterContext *ctx = p;
    FIREqualizerContext *s = ctx->priv;
    uint64_t count, error, issue;
    av_assert0(vive_fireq_entry((uint8_t *)s->gain_entry_tbl, sizeof(s->gain_entry_tbl),
                                s->nb_gain_entry, s->gain_entry_err, AVERROR(EINVAL),
                                av_double2int(freq), av_double2int(gain), HAVE_BIGENDIAN,
                                &count, &error, &issue));
    s->nb_gain_entry = count;
    s->gain_entry_err = (int)error;
    switch (issue) {
    case 1: av_log(ctx, AV_LOG_ERROR, "entry table overflow.\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "nan frequency (%g, %g).\n", freq, gain); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "unsorted frequency (%g, %g).\n", freq, gain); break;
    }
    return 0;
}

static double gain_interpolate_func(void *p, double freq)
{
    FIREqualizerContext *s = ((AVFilterContext *)p)->priv;
    uint64_t bits;
    av_assert0(vive_fireq_linear((const uint8_t *)s->gain_entry_tbl,
                                 s->nb_gain_entry * sizeof(GainEntry), av_double2int(freq),
                                 HAVE_BIGENDIAN, &bits));
    return av_int2double(bits);
}

static double cubic_interpolate_func(void *p, double freq)
{
    FIREqualizerContext *s = ((AVFilterContext *)p)->priv;
    uint64_t bits;
    av_assert0(vive_fireq_cubic((const uint8_t *)s->gain_entry_tbl,
                                s->nb_gain_entry * sizeof(GainEntry), av_double2int(freq),
                                HAVE_BIGENDIAN, &bits));
    return av_int2double(bits);
}
#endif
