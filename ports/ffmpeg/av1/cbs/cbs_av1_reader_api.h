/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_AV1_READER_API_H
#define VIVE_CBS_AV1_READER_API_H
#include "cbs_instance.h"
bool VIVE_CBS_ROOT(av1_split)(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_read_unit)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define CBS_AV1_OBU_HEADER VIVE_CBS_HOST(av1_obu_header)
bool CBS_AV1_OBU_HEADER(uint64_t job, uint64_t *status, uint64_t *kind, uint64_t *sized, uint64_t *extension);
#define CBS_AV1_OBU_LENGTH VIVE_CBS_HOST(av1_obu_length)
bool CBS_AV1_OBU_LENGTH(uint64_t job, uint64_t *status, uint64_t *length);
#define CBS_AV1_BIT_POSITION VIVE_CBS_HOST(av1_bit_position)
bool CBS_AV1_BIT_POSITION(uint64_t job, uint64_t *bits);
#define CBS_AV1_READ_LOG VIVE_CBS_HOST(av1_read_log)
bool CBS_AV1_READ_LOG(uint64_t job, uint64_t reason, uint64_t a, uint64_t b);
#define CBS_AV1_SPLIT_AT VIVE_CBS_HOST(av1_split_at)
bool CBS_AV1_SPLIT_AT(uint64_t job, uint64_t offset, uint64_t length);
#define CBS_AV1_APPEND VIVE_CBS_HOST(av1_append)
bool CBS_AV1_APPEND(uint64_t job, uint64_t offset, uint64_t length, uint64_t kind, uint64_t *status);
#define CBS_AV1_ALLOC_UNIT VIVE_CBS_HOST(av1_alloc_unit)
bool CBS_AV1_ALLOC_UNIT(uint64_t job, uint64_t *status);
#define CBS_AV1_START_UNIT VIVE_CBS_HOST(av1_start_unit)
bool CBS_AV1_START_UNIT(uint64_t job, uint64_t *status);
#define CBS_AV1_SET_SIZE VIVE_CBS_HOST(av1_set_size)
bool CBS_AV1_SET_SIZE(uint64_t job, uint64_t size);
#define CBS_AV1_LAYER VIVE_CBS_HOST(av1_layer)
bool CBS_AV1_LAYER(uint64_t job, uint64_t *point, uint64_t *temporal, uint64_t *spatial);
#define CBS_AV1_PARSE_SYNTAX VIVE_CBS_HOST(av1_parse_syntax)
bool CBS_AV1_PARSE_SYNTAX(uint64_t job, uint64_t type, uint64_t *status);
#define CBS_AV1_POINT_SETTING VIVE_CBS_HOST(av1_point_setting)
bool CBS_AV1_POINT_SETTING(uint64_t job, uint64_t *selected, uint64_t *max);
#define CBS_AV1_SELECT_POINT VIVE_CBS_HOST(av1_select_point)
bool CBS_AV1_SELECT_POINT(uint64_t job, uint64_t index);
#define CBS_AV1_KEEP_SEQUENCE VIVE_CBS_HOST(av1_keep_sequence)
bool CBS_AV1_KEEP_SEQUENCE(uint64_t job);
#define CBS_AV1_TILE_REFERENCE VIVE_CBS_HOST(av1_tile_reference)
bool CBS_AV1_TILE_REFERENCE(uint64_t job, uint64_t target, uint64_t offset, uint64_t length, uint64_t *status);
#define CBS_AV1_READ_TRAILING VIVE_CBS_HOST(av1_read_trailing)
bool CBS_AV1_READ_TRAILING(uint64_t job, uint64_t count, uint64_t *status);
#endif
