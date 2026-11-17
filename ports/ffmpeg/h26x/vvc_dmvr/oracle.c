/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VVC_INTER_SOURCE

void OBSERVE(refine)(VVCLocalContext *, MvField *, MvField *, int *, const VVCFrame *, const VVCFrame *,
                     int, int, int, int);
void OBSERVE(store)(VVCFrameContext *, int, int, int, int, const MvField *);

void OBSERVE(refine)(VVCLocalContext *lc, MvField *mv, MvField *original, int *bdof,
                     const VVCFrame *a, const VVCFrame *b, int x, int y, int w, int h)
{
    dmvr_mv_refine(lc, mv, original, bdof, a, b, x, y, w, h);
}

void OBSERVE(store)(VVCFrameContext *fc, int x, int y, int w, int h, const MvField *mv)
{
    set_dmvr_info(fc, x, y, w, h, mv);
}
