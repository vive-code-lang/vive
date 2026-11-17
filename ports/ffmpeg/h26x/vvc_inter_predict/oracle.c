/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VVC_INTER_SOURCE

int OBSERVE(refs)(const VVCLocalContext *, VVCRefPic *[2], const MvField *);
void OBSERVE(regular)(VVCLocalContext *, const MvField *, const MvField *, int, int, int, int, int, int);

int OBSERVE(refs)(const VVCLocalContext *lc, VVCRefPic *refs[2], const MvField *mv)
{
    return pred_get_refs(lc, refs, mv);
}
void OBSERVE(regular)(VVCLocalContext *lc, const MvField *mv, const MvField *orig,
                      int x, int y, int w, int h, int optical, int first)
{
    pred_regular(lc, mv, orig, x, y, w, h, optical, first);
}
