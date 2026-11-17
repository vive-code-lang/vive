/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_REFSTRUCT_H
#define VIVE_REFSTRUCT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_refstruct_zero(uint8_t *buf, size_t len);
bool vive_refstruct_alloc(uint64_t job, uint64_t size, uint64_t flags, uint64_t header, uint64_t maximum, uint64_t *result);
bool vive_refstruct_hold(uint64_t ptr, uint64_t *result);
bool vive_refstruct_exclusive(uint64_t ptr, uint64_t *result);
bool vive_refstruct_unref(uint64_t slot);
bool vive_refstruct_replace(uint64_t slot, uint64_t src);
bool vive_refstruct_flags(uint64_t requested, uint64_t reset, uint64_t free, uint64_t *entry, uint64_t *policy);
bool vive_refstruct_open_pool(uint64_t job, uint64_t requested, uint64_t reset, uint64_t free, uint64_t *result);
bool vive_refstruct_release_pool(uint64_t pool);
bool vive_refstruct_return_entry(uint64_t pool, uint64_t entry);
bool vive_refstruct_close_pool(uint64_t pool);
bool vive_refstruct_get(uint64_t pool, uint64_t *result);

bool ff_vive_rs_mem_new(uint64_t job, uint64_t extent, uint64_t *ptr);
bool ff_vive_rs_mem_free(uint64_t ptr);
bool ff_vive_rs_paint(uint64_t ptr, uint64_t size);
bool ff_vive_rs_slot_get(uint64_t slot, uint64_t *ptr);
bool ff_vive_rs_slot_set(uint64_t slot, uint64_t ptr);
bool ff_vive_rs_count_add(uint64_t ptr);
bool ff_vive_rs_count_sub(uint64_t ptr, uint64_t *prior);
bool ff_vive_rs_count_read(uint64_t ptr, uint64_t *count);
bool ff_vive_rs_user_finalizer(uint64_t ptr);
bool ff_vive_rs_allocation_finalizer(uint64_t ptr);
bool ff_vive_rs_pool_shell(uint64_t job, uint64_t entry_flags, uint64_t policy, uint64_t *ptr);
bool ff_vive_rs_pool_init_mutex(uint64_t p);
bool ff_vive_rs_pool_lock(uint64_t p);
bool ff_vive_rs_pool_unlock(uint64_t p);
bool ff_vive_rs_pool_destroy_mutex(uint64_t p);
bool ff_vive_rs_pool_shape(uint64_t p, uint64_t *size, uint64_t *flags);
bool ff_vive_rs_pool_count_add(uint64_t p);
bool ff_vive_rs_pool_count_sub(uint64_t p, uint64_t *prior);
bool ff_vive_rs_pool_finalizer(uint64_t p);
bool ff_vive_rs_pool_head(uint64_t p, uint64_t *entry);
bool ff_vive_rs_pool_reuse(uint64_t p, uint64_t ptr);
bool ff_vive_rs_pool_new_entry(uint64_t p, uint64_t *ptr);
bool ff_vive_rs_pool_initialize(uint64_t p, uint64_t obj, uint64_t *status);
bool ff_vive_rs_pool_reset_entry(uint64_t p, uint64_t obj);
bool ff_vive_rs_pool_entry_finalizer(uint64_t p, uint64_t obj);
bool ff_vive_rs_pool_closed(uint64_t p, uint64_t *yes);
bool ff_vive_rs_pool_store_head(uint64_t p, uint64_t ptr);
bool ff_vive_rs_pool_store_next(uint64_t ptr, uint64_t next);
bool ff_vive_rs_pool_mark_closed(uint64_t p);
bool ff_vive_rs_pool_next(uint64_t ptr, uint64_t *next);
#endif
