/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MV_FIELD_LAYOUT_H
#define VIVE_VVC_MV_FIELD_LAYOUT_H
#include <stddef.h>
#include "libavcodec/vvc/ctu.h"

/* Checked workers borrow FFmpeg's native table, including its record stride. */
_Static_assert(sizeof(Mv) == 8 && offsetof(Mv, x) == 0 && offsetof(Mv, y) == 4 &&
               sizeof(MvField) == 24 && offsetof(MvField, mv) == 0 &&
               offsetof(MvField, ref_idx) == 16 && offsetof(MvField, hpel_if_idx) == 18 &&
               offsetof(MvField, bcw_idx) == 19 && offsetof(MvField, pred_flag) == 20 &&
               offsetof(MvField, ciip_flag) == 21, "VVC native motion-field layout");
#endif
