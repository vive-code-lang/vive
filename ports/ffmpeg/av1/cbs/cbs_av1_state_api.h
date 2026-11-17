/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_AV1_STATE_API_H
#define VIVE_CBS_AV1_STATE_API_H
#include "cbs_instance.h"
bool VIVE_CBS_ROOT(av1_release)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_metadata_drop)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_tile_shift)(uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_relative)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define CBS_AV1_DROP_SEQUENCE VIVE_CBS_HOST(av1_drop_sequence)
#define CBS_AV1_DROP_FRAME_HEADER VIVE_CBS_HOST(av1_drop_header)
#define CBS_AV1_RESET_REFS VIVE_CBS_HOST(av1_reset_refs)
#define CBS_AV1_DROP_METADATA VIVE_CBS_HOST(av1_drop_metadata)
bool CBS_AV1_DROP_SEQUENCE(uint64_t);
bool CBS_AV1_DROP_FRAME_HEADER(uint64_t);
bool CBS_AV1_RESET_REFS(uint64_t);
bool CBS_AV1_DROP_METADATA(uint64_t, uint64_t);
#endif
