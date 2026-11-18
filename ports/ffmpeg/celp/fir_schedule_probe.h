/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Configure only. Multiple quiet and signaling NaNs identify the native
 * instruction's source operand choices for each vector, scalar and tail. */
#include "fir_adapter.h"

#include "probe_values.h"

static int vive_celp_operands_match(int circle, int schedule)
{
    const int counts[] = { 1, 7, 17 }, inputs[] = { 16, 68, 87 };
    for (unsigned k = 0; k < sizeof(counts) / sizeof(*counts); k++) {
        int count = counts[k];
        for (unsigned j = 0; j < sizeof(inputs) / sizeof(*inputs); j++)
            for (int trial = 0; trial < 48; trial++) {
                _Alignas(64) float a[192], b[192];
                uint32_t state = 0xa492a3b9 + trial;
                for (unsigned i = 0; i < sizeof(a) / sizeof(*a); i++)
                    a[i] = av_int2float(vive_celp_probe_bits(&state));
                memcpy(b, a, sizeof(a));
                float gain = av_int2float(vive_celp_probe_bits(&state));
                int input = inputs[j], other = trial & 1 ? 152 : 82, lag = trial % (count + 1);
                feclearexcept(FE_ALL_EXCEPT);
                if (circle)
                    ff_celp_circ_addf(a + 72, a + input, a + other, lag, gain, count);
                else
                    ff_celp_lp_zero_synthesis_filterf(a + 72, a + other, a + input, count, 15);
                int flags = fetestexcept(FE_ALL_EXCEPT);
                feclearexcept(FE_ALL_EXCEPT);
                bool ok;
                if (circle)
                    ok = vive_celp_circ_addf(b + 72, b + input, b + other, lag, gain, count, schedule);
                else
                    ok = vive_celp_zero_synthesis_filterf(b + 72, b + other, b + input, count, 15, schedule);
                if (!ok || flags != fetestexcept(FE_ALL_EXCEPT) || memcmp(a, b, sizeof(a)))
                    return 0;
            }
    }
    return 1;
}

static void vive_celp_report_operands(int group)
{
    unsigned fir = 0, circle = 0;
    fesetround(FE_TONEAREST);
    while (fir < 4 && !vive_celp_operands_match(0, group | (fir << 8))) fir++;
    while (circle < 8 && !vive_celp_operands_match(1, circle)) circle++;
    if (fir < 4) printf("#define VIVE_CELP_FIR_EXPRESSION %u\n", fir);
    if (circle < 8) printf("#define VIVE_CELP_CIRC_SCHEDULE %u\n", circle);
}
