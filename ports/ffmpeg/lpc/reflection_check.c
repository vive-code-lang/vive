/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/lpc.h"
#include "lpc_arithmetic.h"
#include "vive_lpc.h"

static uint32_t random_word(uint32_t *state)
{
    *state = *state * 1664525u + 1013904223u;
    return *state;
}

static int compare(int n, int order, int pattern, int rounding, unsigned *cases)
{
    LPCContext ctx = {0};
    int32_t samples[512];
    float floating[512];
    double expected[32], actual[32], window[32 + 512 + 2] = {0}, scratch[1100];
    unsigned mode = vive_lpc_arithmetic(order);
    uint32_t state = 1789;
    for (int i = 0; i < n; ++i) {
        int32_t noise = (int32_t)random_word(&state) / 256;
        samples[i] = pattern == 0 ? noise : pattern == 1 ? (i % 7 - 3) * 65536 :
                     pattern == 2 ? (i == n / 2) * 1048576 : 0;
        floating[i] = (float)samples[i] / 8388608.0f;
    }
    if (ff_lpc_init(&ctx, n, order, FF_LPC_TYPE_LEVINSON) < 0)
        return 1;
    for (int kind = 0; kind < 2; ++kind) {
        uint64_t signal, ratio;
        int ok;
        memset(expected, 0x5a, sizeof(expected));
        memcpy(actual, expected, sizeof(actual));
        if (kind) {
            double value = ff_lpc_calc_ref_coefs_f(&ctx, floating, n, order, expected);
            memcpy(&signal, &value, sizeof(signal));
            ok = vive_ff_lpc_ref_f32((const uint8_t *)floating, n * sizeof(*floating),
                (uint8_t *)actual, sizeof(actual), (uint8_t *)window, sizeof(window),
                (uint8_t *)scratch, sizeof(scratch), n, order, 32, HAVE_BIGENDIAN, mode, &ratio);
        } else {
            signal = (uint64_t)ff_lpc_calc_ref_coefs(&ctx, samples, order, expected);
            ok = vive_ff_lpc_ref_i32((const uint8_t *)samples, n * sizeof(*samples),
                (uint8_t *)actual, sizeof(actual), (uint8_t *)(window + 32), sizeof(window) - 32 * sizeof(double),
                (uint8_t *)scratch, sizeof(scratch), n, order, HAVE_BIGENDIAN, mode);
            ratio = (uint64_t)order;
        }
        if (!ok || signal != ratio || memcmp(actual, expected, sizeof(actual))) {
            int k = 0;
            while (k < order && !memcmp(&actual[k], &expected[k], sizeof(double)))
                ++k;
            fprintf(stderr, "reflection %s n=%d order=%d pattern=%d rounding=%d "
                    "coefficient=%d stock=%a checked=%a signal=%llx/%llx\n",
                    kind ? "float" : "integer", n, order, pattern, rounding, k,
                    k < order ? expected[k] : 0, k < order ? actual[k] : 0,
                    (unsigned long long)signal, (unsigned long long)ratio);
            ff_lpc_end(&ctx);
            return 1;
        }
        ++*cases;
    }
    ff_lpc_end(&ctx);
    return 0;
}

int main(void)
{
    const int lengths[] = {32, 65, 256, 511};
    const int orders[] = {1, 4, 12, 16};
    const int directions[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    unsigned compared = 0;
    for (int d = 0; d < 4; ++d) {
        fesetround(directions[d]);
        for (int cpu = 0; cpu < 2; ++cpu) {
            av_force_cpu_flags(cpu ? 0 : -1);
            for (int n = 0; n < 4; ++n)
                for (int k = 0; k < 4; ++k)
                    for (int p = 0; p < 4; ++p)
                        if (compare(lengths[n], orders[k], p, d, &compared))
                            return 1;
        }
    }
    printf("%u integer/float reflection comparisons\n", compared);
    return 0;
}
