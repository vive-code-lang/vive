/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/common.h"
#include "libavcodec/sbr.h"
#if USE_FIXED
#include "libavutil/softfloat.h"
#endif
#include "pinned_gain.h"
#include <sbr_gain_adapter.h>

static SpectralBandReplication ref, checked;
static unsigned rng = 41;

static unsigned sample(void)
{
    rng = rng * 1664525U + 1013904223U;
    return rng >> 8;
}

static AAC_FLOAT level(int magnitude, int frac)
{
#if USE_FIXED
    return av_int2sf(magnitude, frac);
#else
    return ldexpf(magnitude, -frac);
#endif
}

static int compare(const char *name, const AAC_FLOAT *a, const AAC_FLOAT *b, int run)
{
    for (int i = 0; i < 8 * 48; i++) {
        if (!memcmp(a+i, b+i, sizeof(*a)))
            continue;
        uint64_t original = 0, actual = 0;
        memcpy(&original, a+i, sizeof(*a));
        memcpy(&actual, b+i, sizeof(*b));
        fprintf(stderr, "%s case=%d e=%d band=%d original=%016"PRIx64" checked=%016"PRIx64"\n",
                name, run, i / 48, i % 48, original, actual);
        return 1;
    }
    return 0;
}

int main(void)
{
    for (int run = 0; run < 192; run++) {
        int width = 1 + run * 19 % 48;
        int attacks[2] = { run % 10 - 2, run / 4 % 10 - 2 };
        memset(&ref, 0, sizeof(ref));
        ref.n_lim = run % 29 + 1;
        ref.kx[1] = 4 + run % 12;
        ref.bs_limiter_gains = run % 4;
        ref.data[0].bs_num_env = run / 2 % 9;
        for (int i = 0; i <= ref.n_lim; i++)
            ref.f_tablelim[i] = ref.kx[1] + i * width / ref.n_lim;
        for (int e = 0; e < 8; e++)
            for (int b = 0; b < 48; b++) {
                ref.e_origmapped[e][b] = level(sample() % 2048, (b * 7 + run) % 23);
                ref.e_curr[e][b] = level(sample() % 2048, (b + e * 3) % 21);
                ref.q_mapped[e][b] = level(sample() % 64, (run + b) % 13);
                if ((run + b) % 9 == 0)
                    ref.e_curr[e][b] = level(0, 0);
                if ((run + e) % 11 == 0)
                    ref.e_origmapped[e][b] = level(0, 0);
                if ((run + b + e) % 5 == 0)
                    ref.q_mapped[e][b] = level(0, 0);
                ref.s_mapped[e][b] = sample() % 2;
                ref.data[0].s_indexmapped[e+1][b] = sample() % 5 == 0;
                ref.gain[e][b] = ref.q_m[e][b] = ref.s_m[e][b] = level(7, 0);
            }
        checked = ref;
        upstream_gain(&ref, &ref.data[0], attacks);
        sbr_gain_calc(&checked, &checked.data[0], attacks);
        if (compare("gain", &ref.gain[0][0], &checked.gain[0][0], run) ||
            compare("noise", &ref.q_m[0][0], &checked.q_m[0][0], run) ||
            compare("sine", &ref.s_m[0][0], &checked.s_m[0][0], run))
            return 1;
    }
    printf("%s: 192 limiter/envelope cases, 221184 persistent channel values, exact\n",
           USE_FIXED ? "fixed" : "float");
}
