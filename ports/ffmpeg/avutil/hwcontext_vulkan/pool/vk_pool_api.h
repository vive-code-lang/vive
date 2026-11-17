/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_POOL_API_H
#define VIVE_VK_POOL_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkhwp_defaults(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_one_layer(uint64_t);
bool ff_vkhwp_linear_tiling(uint64_t);
bool ff_vkhwp_find_format(uint64_t, uint64_t *);
bool ff_vkhwp_format_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_fallback_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_format_support(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_usage_masks(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_image_masks(uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_features(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_store_flags(uint64_t, uint64_t, uint64_t);
bool ff_vkhwp_profile_count(uint64_t, uint64_t *);
bool ff_vkhwp_profile(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_failure(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_lock_callbacks(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_set_lock(uint64_t, uint64_t);
bool ff_vkhwp_queues(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_pool_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_test_image(uint64_t, uint64_t *);
bool ff_vkhwp_image_mod(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_mod_count(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_mod_alloc(uint64_t, uint64_t *);
bool ff_vkhwp_mod_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_mod_key(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_mod_store(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwp_free_ptr(uint64_t);
bool ff_vkhwp_test_free(uint64_t);
bool ff_vkhwp_has_pool(uint64_t, uint64_t *);
bool ff_vkhwp_install_pool(uint64_t, uint64_t *);
bool vive_vkhwp_frames_init(uint64_t, uint64_t *);
bool ff_vkhwp_owned_modifiers(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_drop_mod(uint64_t, uint64_t);
bool ff_vkhwp_pool_free(uint64_t, uint64_t);
bool ff_vkhwp_tmp_free(uint64_t);
bool vive_vkhwp_frames_uninit(uint64_t);
bool ff_vkhwp_fetch_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_assign_buffer(uint64_t, uint64_t);
bool vive_vkhwp_get_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_create_caps(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_allocate_frame(uint64_t, uint64_t *);
bool ff_vkhwp_image_format(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_create_image(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_create_sem(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_set_tracking(uint64_t, uint64_t, uint64_t);
bool ff_vkhwp_finish_frame(uint64_t);
bool ff_vkhwp_discard(uint64_t);
bool vive_vkhwp_create(uint64_t, uint64_t *);
bool ff_vkhwp_export_caps(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_modifier_list(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_probe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_planes(uint64_t, uint64_t *);
bool ff_vkhwp_allocation_info(uint64_t, uint64_t, uint64_t);
bool ff_vkhwp_pool_create(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_pool_bind(uint64_t, uint64_t *);
bool ff_vkhwp_usage(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_pool_prepare(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_wrap(uint64_t, uint64_t *);
bool vive_vkhwp_pool(uint64_t, uint64_t *);
bool ff_vkhwp_mem_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_mem_type(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_no_type(uint64_t, uint64_t *);
bool ff_vkhwp_alloc(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_merge_flags(uint64_t, uint64_t);
bool vive_vkhwp_memory(uint64_t, uint64_t *);
bool ff_vkhwp_release_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_sem_present(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_wait_sems(uint64_t, uint64_t);
bool ff_vkhwp_release_private(uint64_t);
bool ff_vkhwp_destroy_image(uint64_t, uint64_t);
bool ff_vkhwp_free_mem(uint64_t, uint64_t);
bool ff_vkhwp_destroy_sem(uint64_t, uint64_t);
bool ff_vkhwp_free_frame_struct(uint64_t);
bool vive_vkhwp_release_frame(uint64_t);
bool ff_vkhwp_bind_policy(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwp_has_image(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_requirements(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwp_alloc_image(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwp_record_bind(uint64_t, uint64_t, uint64_t);
bool ff_vkhwp_bind_all(uint64_t, uint64_t, uint64_t *);
bool vive_vkhwp_bind(uint64_t, uint64_t *);

#endif
