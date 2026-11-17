/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_AV1_FIELDS_API_H
#define VIVE_CBS_AV1_FIELDS_API_H
#include "cbs_instance.h"
#include "cbs_av1_reader_api.h"
#include "cbs_av1_state_api.h"
#include "cbs_av1_writer_api.h"
bool VIVE_CBS_ROOT(av1_field_read)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool VIVE_CBS_ROOT(av1_field_write)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool VIVE_CBS_ROOT(av1_sub_read)(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool VIVE_CBS_ROOT(av1_sub_write)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define CBS_AV1_READ_PREFIX VIVE_CBS_HOST(av1_read_prefix)
#define CBS_AV1_READ_SUFFIX VIVE_CBS_HOST(av1_read_suffix)
#define CBS_AV1_WRITE_PREFIX VIVE_CBS_HOST(av1_write_prefix)
#define CBS_AV1_WRITE_SUFFIX VIVE_CBS_HOST(av1_write_suffix)
bool CBS_AV1_READ_PREFIX(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool CBS_AV1_READ_SUFFIX(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool CBS_AV1_WRITE_PREFIX(uint64_t, uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_WRITE_SUFFIX(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
