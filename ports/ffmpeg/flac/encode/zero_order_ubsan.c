/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* The unmodified FFmpeg 8.1.1 LPC implementation is the only codec under test. */
#include "libavcodec/lpc.h"

int main(void)
{
    LPCContext ctx = { 0 };
    int32_t samples[128], coefs[MAX_LPC_ORDER][MAX_LPC_ORDER];
    int shifts[MAX_LPC_ORDER];
    for (int i = 0; i < 128; ++i)
        samples[i] = i - 64;
    if (ff_lpc_init(&ctx, 128, 8, FF_LPC_TYPE_LEVINSON) < 0)
        return 1;
    ff_lpc_calc_coefs(&ctx, samples, 128, 0, 8, 15, coefs, shifts,
                      FF_LPC_TYPE_LEVINSON, 2, ORDER_METHOD_SEARCH, 0, 15, 0);
    ff_lpc_end(&ctx);
    return 0;
}
