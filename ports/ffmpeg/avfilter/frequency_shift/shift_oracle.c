/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* The oracle uses the pinned upstream coefficients and channel workers. */
#include "libavfilter/af_afreqshift.c"

__attribute__((visibility("default")))
void oracle_taps(int order, int rate, double *wide, float *narrow)
{
    compute_coefs(wide, narrow, 2 * order, 40. / rate);
}

__attribute__((visibility("default")))
void oracle_channel(int wide, int frequency, int count, int order, int rate, int64_t position,
                    double shift, double level, const uint8_t *src, uint8_t *dst, uint8_t *history)
{
    const int width = wide ? sizeof(double) : sizeof(float);
    double state[4][2 * MAX_NB_COEFFS] = { 0 };
    AVFrame frames[4] = { 0 }, in = { .nb_samples = count, .sample_rate = rate }, out = { 0 };
    AFreqShift s = { .shift = shift, .level = level, .nb_coeffs = order, .in_samples = position,
                     .i1 = &frames[0], .o1 = &frames[1], .i2 = &frames[2], .o2 = &frames[3] };
    AVFilterContext ctx = { .priv = &s };
    in.extended_data = in.data; in.data[0] = (uint8_t *)src;
    out.extended_data = out.data; out.data[0] = dst;
    for (int h = 0; h < 4; h++) {
        frames[h].extended_data = frames[h].data;
        frames[h].data[0] = (uint8_t *)state[h];
        for (int j = 0; j < 2 * order; j++)
            memcpy(frames[h].data[0] + j * width, history + (4 * j + h) * width, width);
    }
    compute_coefs(s.cd, s.cf, 2 * order, 40. / rate);
    if (wide)
        (frequency ? ffilter_channel_dbl : pfilter_channel_dbl)(&ctx, 0, &in, &out);
    else
        (frequency ? ffilter_channel_flt : pfilter_channel_flt)(&ctx, 0, &in, &out);
    for (int h = 0; h < 4; h++)
        for (int j = 0; j < 2 * order; j++)
            memcpy(history + (4 * j + h) * width, frames[h].data[0] + j * width, width);
}
