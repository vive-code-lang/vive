/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_FRAME_API_H
#define VIVE_AV1_SYNTAX_FRAME_API_H
#include "cbs_instance.h"
#define AV1_FRAME_READ     VIVE_CBS_HOST(av1_frame_state_read)
#define AV1_FRAME_WRITE    VIVE_CBS_HOST(av1_frame_state_write)
#define AV1_FRAME_TRANSFER VIVE_CBS_HOST(av1_frame_state_transfer)
#define AV1_FRAME_ZERO     VIVE_CBS_HOST(av1_frame_zero_ref)
#define AV1_FRAME_CHILD    VIVE_CBS_HOST(av1_frame_child)
#define AV1_FRAME_EVENT    VIVE_CBS_HOST(av1_frame_event)
#define AV1_FRAME_CURSOR   VIVE_CBS_HOST(av1_frame_cursor)
#define AV1_FRAME_CACHE    VIVE_CBS_HOST(av1_frame_cache)
#define AV1_FRAME_EXACT    VIVE_CBS_HOST(av1_frame_exact)
bool AV1_FRAME_READ(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool AV1_FRAME_WRITE(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool AV1_FRAME_TRANSFER(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool AV1_FRAME_ZERO(uint64_t, uint64_t);
bool AV1_FRAME_CHILD(uint64_t, uint64_t);
bool AV1_FRAME_EVENT(uint64_t, uint64_t, uint64_t);
bool AV1_FRAME_CURSOR(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool AV1_FRAME_CACHE(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool AV1_FRAME_EXACT(uint64_t, uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_uncompressed)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_copy)(uint64_t, const uint8_t *, size_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_header)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_obu)(uint64_t);
#endif
