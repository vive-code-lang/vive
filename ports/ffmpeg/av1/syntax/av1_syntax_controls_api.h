/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_CONTROLS_API_H
#define VIVE_AV1_SYNTAX_CONTROLS_API_H
#include "cbs_instance.h"
bool VIVE_CBS_ROOT(av1_syntax_segmentation)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_loop_filter)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_skip_mode)(uint64_t);
#define AV1_CONTROL_FILTER_CONTEXT VIVE_CBS_HOST(av1_control_filter_context)
bool AV1_CONTROL_FILTER_CONTEXT(uint64_t, uint64_t *, uint64_t *);
#define AV1_CONTROL_SEGMENT_REF VIVE_CBS_HOST(av1_control_segment_ref)
bool AV1_CONTROL_SEGMENT_REF(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#define AV1_CONTROL_DELTA_REF VIVE_CBS_HOST(av1_control_delta_ref)
bool AV1_CONTROL_DELTA_REF(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
