/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VVC_ACTIVE_CTU

void vvc_filter_syntax_test(VVCLocalContext *lc, int rx, int ry);
void vvc_filter_syntax_test(VVCLocalContext *lc, int rx, int ry)
{
    hls_sao(lc, rx, ry);
    alf_params(lc, rx, ry);
    deblock_params(lc, rx, ry);
}
