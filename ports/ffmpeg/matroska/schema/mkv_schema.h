/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_SCHEMA_H
#define VIVE_MKV_SCHEMA_H

#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_schema_id_width(uint64_t, uint64_t *);
bool vive_mkv_schema_index(uint64_t, uint64_t, uint64_t *);
bool vive_mkv_schema_level(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_schema_nest(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_schema_release(uint64_t, uint64_t);

bool ff_vive_mkv_schema_id(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_schema_level_row(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_schema_new_level(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_schema_full_levels(uint64_t);
bool ff_vive_mkv_schema_field(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                              uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_schema_store_bits(uint64_t, uint64_t);
bool ff_vive_mkv_schema_store_string(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_schema_current_length(uint64_t, uint64_t *);
bool ff_vive_mkv_schema_pop(uint64_t);
bool ff_vive_mkv_schema_parse_element(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_schema_release_string(uint64_t);
bool ff_vive_mkv_schema_release_buffer(uint64_t);
bool ff_vive_mkv_schema_list_storage(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_schema_release_list(uint64_t);
bool ff_vive_mkv_schema_release_child(uint64_t, uint64_t);
#endif
