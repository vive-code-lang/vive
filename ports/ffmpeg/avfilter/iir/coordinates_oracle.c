/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavfilter/af_aiir.c"

__attribute__((visibility("default")))
void oracle_map(double *pairs, int count, int format)
{
    IIRChannel channel = { .nb_ab = { count, 0 }, .ab = { pairs, NULL } };
    AudioIIRContext s = { .iir = &channel, .channels = 1 };
    AVFilterContext ctx = { .priv = &s };
    if (format == 2)
        convert_pr2zp(&ctx, 1);
    else if (format == 3)
        convert_pd2zp(&ctx, 1);
    else
        convert_sp2zp(&ctx, 1);
}

__attribute__((visibility("default")))
void oracle_bilinear(double *source, int count, double *out)
{
    for (int i = 0; i < count; i++)
        out[i] = coef_sf2zf(source, count - 1, i);
}
