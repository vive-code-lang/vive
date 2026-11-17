/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_CONTROL_LAYOUT_H
#define VIVE_VP8_CONTROL_LAYOUT_H
/* The checked views are the original byte fields, with no intermediate copy. */
#define VP8_CONTROL_OFFSET(group, member, offset) \
    _Static_assert(offsetof(VP8Context, group.member) - offsetof(VP8Context, group) == offset, #group "." #member)
VP8_CONTROL_OFFSET(segmentation, enabled, 0);
VP8_CONTROL_OFFSET(segmentation, absolute_vals, 1);
VP8_CONTROL_OFFSET(segmentation, update_map, 2);
VP8_CONTROL_OFFSET(segmentation, update_feature_data, 3);
VP8_CONTROL_OFFSET(segmentation, base_quant, 4);
VP8_CONTROL_OFFSET(segmentation, filter_level, 8);
VP8_CONTROL_OFFSET(filter, simple, 0);
VP8_CONTROL_OFFSET(filter, level, 1);
VP8_CONTROL_OFFSET(filter, sharpness, 2);
VP8_CONTROL_OFFSET(lf_delta, enabled, 0);
VP8_CONTROL_OFFSET(lf_delta, update, 1);
VP8_CONTROL_OFFSET(lf_delta, mode[MODE_I4x4], 6);
VP8_CONTROL_OFFSET(lf_delta, ref, 10);
#undef VP8_CONTROL_OFFSET

#endif
