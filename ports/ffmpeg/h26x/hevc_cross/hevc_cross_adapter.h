/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include <vive_hevc_cross.h>

static inline void cross_plane(HEVCLocalContext *lc, int log_size, int component, int add)
{
    uint64_t cells, offset, worker;
    av_assert0(vive_hevc_coefficient_layout(log_size, 0, 0, 0, 0, 0, 0, &cells, &offset, &worker));
    av_assert0(vive_hevc_cross_apply(lc->edge_emu_buffer, cells*sizeof(int16_t), lc->edge_emu_buffer2,
                                     cells*sizeof(int16_t), lc->tu.res_scale_val, add, HAVE_BIGENDIAN, component));
}
