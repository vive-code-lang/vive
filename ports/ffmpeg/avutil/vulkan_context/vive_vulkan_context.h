/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_CONTEXT_H
#define VIVE_VULKAN_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vkc_status(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vkc_flags(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkc_family_count(uint64_t, uint64_t *);
bool ff_vkc_family(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkc_saved_id(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_save_id(uint64_t, uint64_t, uint64_t);
bool ff_vkc_save_count(uint64_t, uint64_t);
bool vive_vkc_queue(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkc_chain_head(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkc_node_mask(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkc_resize_layouts(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_set_layouts(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkc_physical(uint64_t);
bool ff_vkc_layout_counts(uint64_t, uint64_t *, uint64_t *);
bool ff_vkc_memory(uint64_t, uint64_t *);
bool ff_vkc_features(uint64_t);
bool ff_vkc_memory_flags(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_cache_flags(uint64_t, uint64_t);
bool ff_vkc_arrays_present(uint64_t, uint64_t *);
bool ff_vkc_query_families(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_create_array(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkc_free_array(uint64_t, uint64_t);
bool ff_vkc_queue_header(uint64_t, uint64_t, uint64_t);
bool ff_vkc_matrix_query(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_matrix_header(uint64_t, uint64_t);
bool vive_vkc_properties(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkc_unref(uint64_t, uint64_t);
bool ff_vkc_reset(uint64_t, uint64_t);
bool ff_vkc_keep_frames(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_keep_device(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_extension_mask(uint64_t, uint64_t, uint64_t *);
bool ff_vkc_load_functions(uint64_t, uint64_t, uint64_t *);
bool vive_vkc_release(uint64_t);
bool vive_vkc_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
