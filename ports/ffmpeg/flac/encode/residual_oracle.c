/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compiled only for the differential test with the configured stock source. */
#include "libavutil/internal.h"
#include "libavcodec/flacenc.c"

static FlacEncodeContext ctx;

int oracle_fixed(const int32_t *samples, const int64_t *wide, int32_t *res,
                 int n, int order, int bps)
{
    if (bps == 33)
        return !encode_residual_fixed_with_residual_limit_33bps(res, wide, n, order);
    if (bps + order >= 32)
        return !encode_residual_fixed_with_residual_limit(res, samples, n, order);
    encode_residual_fixed(res, samples, n, order);
    return 1;
}

int oracle_lpc(const int32_t *samples, const int64_t *wide, int32_t *res,
               int32_t *coefs, int n, int order, int bps, int shift)
{
    ff_flacencdsp_init(&ctx.flac_dsp);
    ctx.options.lpc_coeff_precision = 15;
    return !lpc_encode_choose_datapath(&ctx, bps, res, samples, wide,
                                       n, order, coefs, shift);
}

int oracle_rice(const int32_t *res, int n, int order, int mode, int low,
                int high, int exact, int32_t *params, uint64_t *estimated,
                uint64_t *encoded)
{
    FlacSubframe *sub = &ctx.frame.subframes[0];
    RiceContext rc = { .coding_mode = mode };
    *estimated = calc_rice_params(&rc, sub->rc_udata, sub->rc_sums,
                                  get_max_p_order(low, n, order),
                                  get_max_p_order(high, n, order),
                                  res, n, order, exact);
    int span = n >> rc.porder;
    *encoded = 0;
    for (int p = 0; p < (1 << rc.porder); ++p) {
        int start = p ? p * span : order;
        params[p] = rc.params[p];
        *encoded += mode + rice_count_exact(res + start, (p + 1) * span - start,
                                            rc.params[p]);
    }
    return rc.porder;
}
