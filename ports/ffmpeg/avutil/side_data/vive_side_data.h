/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_SIDE_DATA_H
#define VIVE_AVUTIL_SIDE_DATA_H
#include <stdbool.h>
#include <stdint.h>

bool vive_sd_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sd_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sd_clone(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sd_find(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sd_free(uint64_t, uint64_t, uint64_t *);
bool vive_sd_index(uint64_t, uint64_t, uint64_t *);
bool vive_sd_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sd_remove(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_sd_array(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sd_buffer_clone(uint64_t, uint64_t *);
bool ff_vive_sd_buffer_input(uint64_t, uint64_t *);
bool ff_vive_sd_buffer_new(uint64_t, uint64_t *);
bool ff_vive_sd_buffer_view(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sd_category(uint64_t, uint64_t *);
bool ff_vive_sd_copy_dictionary(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sd_copy_metadata(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sd_count(uint64_t, uint64_t *);
bool ff_vive_sd_dispose_node(uint64_t);
bool ff_vive_sd_dispose_slot(uint64_t);
bool ff_vive_sd_drop_buffer(uint64_t);
bool ff_vive_sd_drop_dictionary(uint64_t);
bool ff_vive_sd_drop_metadata(uint64_t);
bool ff_vive_sd_drop_payload(uint64_t);
bool ff_vive_sd_drop_table(uint64_t);
bool ff_vive_sd_entry(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sd_entry_payload(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sd_error(uint64_t, uint64_t *);
bool ff_vive_sd_new_entry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sd_properties(uint64_t, uint64_t *);
bool ff_vive_sd_publish_metadata(uint64_t, uint64_t, uint64_t);
bool ff_vive_sd_replace_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sd_reserve(uint64_t, uint64_t);
bool ff_vive_sd_set_count(uint64_t, uint64_t);
bool ff_vive_sd_set_payload(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sd_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sd_store(uint64_t, uint64_t, uint64_t);
bool ff_vive_sd_take_input(uint64_t);
#endif
