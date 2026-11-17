/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VKBIND_H
#define VIVE_VKBIND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vkbind_register(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbind_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbind_offset(uint64_t, uint64_t, uint64_t *);
bool vive_vkbind_images(uint64_t, uint64_t);
bool vive_vkbind_constants(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkbind_bind(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_vkd_alloc_layouts(uint64_t, uint64_t);
bool ff_vive_vkd_alloc_sets(uint64_t, uint64_t);
bool ff_vive_vkd_bind_sets(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_destroy_pool(uint64_t, uint64_t);
bool ff_vive_vkd_diagnostic(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vkd_make_pool(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkd_make_sets(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkd_object(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_pipeline(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_pool_demand(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkd_pool_size(uint64_t, uint64_t *);
bool ff_vive_vkd_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_push_constants(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_push_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_registrations(uint64_t, uint64_t *);
bool ff_vive_vkd_release_layouts(uint64_t);
bool ff_vive_vkd_release_sets(uint64_t);
bool ff_vive_vkd_scale_type(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_set_layout(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_update(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkd_update_plane(uint64_t, uint64_t);

#endif
