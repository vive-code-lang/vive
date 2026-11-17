/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <hevc_cbs_slice_adapter.h>

static int FUNC(slice_segment_header)(CodedBitstreamContext *ctx, RWContext *rw, H265RawSliceHeader *current)
{
    CSLSlice j = { .ctx = ctx, .slice = current, .error = AVERROR_INVALIDDATA,
#ifdef READ
                   .gb = rw
#else
                   .pb = rw
#endif
    };
    uint64_t kind, first, rows, count;
    if (!vive_hevc_cbs_slice_parameters((uintptr_t)&j, &kind, &first))
        return j.error;
    vive_hevc_cbs_slice_grid(j.sps->pic_width_in_luma_samples, j.sps->pic_height_in_luma_samples,
                             j.sps->log2_min_luma_coding_block_size_minus3, j.sps->log2_diff_max_min_luma_coding_block_size,
                             &rows, &count);
    return vive_hevc_cbs_slice_segment((uintptr_t)&j, kind, first, rows, count, HEVC_MAX_ENTRY_POINT_OFFSETS)
           ? 0 : j.error;
}
