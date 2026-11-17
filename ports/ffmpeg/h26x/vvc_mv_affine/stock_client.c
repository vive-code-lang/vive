/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Include pristine FFmpeg so its private construction routines can be exercised
 * independently of picture/CTU availability. The makefile renames its exports. */
#include STOCK_MVS

void reference_affine_model(int recipe, const MvField *a, const MvField *b, const MvField *c,
                            int width, int height, MotionInfo *mi);
void reference_affine_model(int recipe, const MvField *a, const MvField *b, const MvField *c,
                            int width, int height, MotionInfo *mi)
{
    switch (recipe) {
    case 0: affine_merge_const1(a, b, c, mi); break;
    case 1: affine_merge_const2(a, b, c, mi); break;
    case 2: affine_merge_const3(a, b, c, mi); break;
    case 3: affine_merge_const4(a, b, c, mi); break;
    case 4: affine_merge_const5(a, b, mi); break;
    case 5: affine_merge_const6(a, b, width, height, mi); break;
    }
}
