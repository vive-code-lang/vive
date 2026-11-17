/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VVC_CTU_SOURCE
int PALETTE_DECODE(VVCLocalContext *lc, VVCTreeType tree);
int PALETTE_DECODE(VVCLocalContext *lc, VVCTreeType tree)
{
    return hls_palette_coding(lc, tree);
}
