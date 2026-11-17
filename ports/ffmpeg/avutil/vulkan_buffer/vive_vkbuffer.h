/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VKBUFFER_H
#define VIVE_VKBUFFER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vkbuf_select(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_mappings(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_flush_one(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_release_buf(uint64_t, uint64_t);
bool vive_vkbuf_dispose(uint64_t, uint64_t);
bool vive_vkbuf_new_ref(uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_pooled(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkbuf_host_map(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_vkb_address_chain(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_allocate_req(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_bind_memory(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_capacity(uint64_t, uint64_t *);
bool ff_vive_vkb_clear_handles(uint64_t);
bool ff_vive_vkb_create_buf(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_debug_create(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_dedicated(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_destroy_buf(uint64_t, uint64_t);
bool ff_vive_vkb_device_address(uint64_t, uint64_t);
bool ff_vive_vkb_drop(uint64_t);
bool ff_vive_vkb_drop_host(uint64_t);
bool ff_vive_vkb_fetch(uint64_t, uint64_t *);
bool ff_vive_vkb_free_memory(uint64_t, uint64_t);
bool ff_vive_vkb_free_record(uint64_t);
bool ff_vive_vkb_grow(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_handles(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vkb_has_device(uint64_t, uint64_t *);
bool ff_vive_vkb_host_props(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vkb_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vkb_invalidate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_item(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_map_memory(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vkb_map_one(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_memory_alloc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_missing(uint64_t, uint64_t);
bool ff_vive_vkb_new_pool(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_pool_at(uint64_t, uint64_t *);
bool ff_vive_vkb_prepare_import(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_publish_host(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_publish_size(uint64_t, uint64_t);
bool ff_vive_vkb_range(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_range_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vkb_record_flags(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_requirements(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vkb_reset(uint64_t);
bool ff_vive_vkb_retain(uint64_t, uint64_t *);
bool ff_vive_vkb_set_mapping(uint64_t, uint64_t);
bool ff_vive_vkb_set_out(uint64_t, uint64_t, uint64_t);
bool ff_vive_vkb_set_result(uint64_t, uint64_t);
bool ff_vive_vkb_spawn(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_unmap_memory(uint64_t, uint64_t);
bool ff_vive_vkb_unmap_one(uint64_t, uint64_t);
bool ff_vive_vkb_wrap_record(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_writeback(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vkb_zero_record(uint64_t, uint64_t *);

#endif
