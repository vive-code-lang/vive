/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_DS_API_H
#define VIVE_VK_DS_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkhwq_count_families(uint64_t, uint64_t *);
bool ff_vkhwq_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwq_initialize(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_fetch(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwq_row(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_types(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_selected(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwq_record(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwq_publish_count(uint64_t, uint64_t);
bool ff_vkhwq_free(uint64_t);
bool ff_vkhwq_log_empty(uint64_t);
bool ff_vkds_extension_list(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkds_name_at(uint64_t, uint64_t, uint64_t *);
bool ff_vkds_optional_count(uint64_t *);
bool ff_vkds_match_name(uint64_t, uint64_t, uint64_t *);
bool ff_vkds_add_extensions(uint64_t, uint64_t);
bool ff_vkds_load_functions(uint64_t, uint64_t *);
bool ff_vkds_log_loader(uint64_t);
bool ff_vkds_properties(uint64_t, uint64_t *);
bool ff_vkds_log_host_alignment(uint64_t);
bool ff_vkds_semaphore(uint64_t);
bool ff_vkds_lock_table(uint64_t, uint64_t, uint64_t *);
bool ff_vkds_lock_row(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkds_init_mutex(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkds_remember(uint64_t, uint64_t, uint64_t);
bool ff_vkds_log_mutex(uint64_t, uint64_t);
bool ff_vkds_lock_counts(uint64_t, uint64_t *);
bool ff_vkds_initialized(uint64_t, uint64_t, uint64_t *);
bool ff_vkds_destroy_mutex(uint64_t, uint64_t, uint64_t);
bool ff_vkds_free_row(uint64_t, uint64_t);
bool ff_vkds_free_table(uint64_t);
bool ff_vkds_detach(uint64_t);
bool ff_vkds_lock(uint64_t, uint64_t, uint64_t);
bool ff_vkds_unlock(uint64_t, uint64_t, uint64_t);
bool ff_vkds_selected_count(uint64_t, uint64_t *);
bool ff_vkds_legacy_state(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkds_log_legacy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkds_image_family(uint64_t, uint64_t, uint64_t);
bool ff_vkds_image_count(uint64_t, uint64_t);
bool ff_vkds_sync_callbacks(uint64_t, uint64_t *, uint64_t *);
bool ff_vkds_set_lock(uint64_t);
bool ff_vkds_set_unlock(uint64_t);
bool ff_vkds_memory_props(uint64_t);
bool ff_vkds_attach(uint64_t);
bool ff_vkds_load_props(uint64_t);
bool ff_vkds_find_queue(uint64_t, uint64_t, uint64_t);
bool ff_vkds_handles(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkds_destroy_device(uint64_t);
bool ff_vkds_destroy_debug(uint64_t);
bool ff_vkds_destroy_instance(uint64_t);
bool ff_vkds_close_library(uint64_t);
bool vive_vkds_free_device(uint64_t);
bool vive_vkds_uninit(uint64_t);
bool vive_vkds_queue_lock(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkds_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
