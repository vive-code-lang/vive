/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include "libavcodec/lpc.h"
#include "lpc_arithmetic.h"

int flac_stock_lpc(const int32_t *samples, int32_t coefs[][MAX_LPC_ORDER],
                   int32_t *shifts, int count, int lo, int hi, int precision,
                   int kind, int passes, int method, int min_shift, int max_shift, int zero_shift)
{
    LPCContext ctx = {0};
    int order = ff_lpc_init(&ctx, count, hi, kind);
    if (order < 0)
        return order;
    order = ff_lpc_calc_coefs(&ctx, samples, count, lo, hi, precision, coefs,
                              shifts, kind, passes, method, min_shift, max_shift, zero_shift);
    ff_lpc_end(&ctx);
    return order;
}

unsigned flac_stock_lpc_arithmetic(unsigned order)
{
    return vive_lpc_arithmetic(order);
}

int flac_test_set_round(unsigned mode)
{
    static const int directions[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    return fesetround(directions[mode]);
}

void flac_test_seed_flags(void)
{
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
}

int flac_test_flags(void)
{
    return fetestexcept(FE_ALL_EXCEPT);
}
