/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/vvc/ctu.h"

typedef struct ProbeBlock {
    VVCLocalContext *lc;
    VVCFrameContext *fc;
    const VVCRefPic *reference;
    const Mv *motion;
    int y, height;
} ProbeBlock;

int probe_copied_pixel(const ProbeBlock *block, int completed_rows);
void probe_schedule(VVCFrameContext *fc, const SliceContext *sc, const ProbeBlock *block);
void probe_wakeup(VVCFrame *ref, int required_row, const ProbeBlock *block);
