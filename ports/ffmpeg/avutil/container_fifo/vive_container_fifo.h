/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CONTAINER_FIFO_H
#define VIVE_CONTAINER_FIFO_H
#include <stdbool.h>
#include <stdint.h>

bool vive_cf_alloc(uint64_t, uint64_t *);
bool vive_cf_free(uint64_t, uint64_t *);
bool vive_cf_destroy(uint64_t, uint64_t *);
bool vive_cf_init_entry(uint64_t, uint64_t, uint64_t *);
bool vive_cf_used(uint64_t, uint64_t *);
bool vive_cf_peek(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_cf_access(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cf_range(uint64_t, uint64_t, uint64_t *);
bool vive_cf_drain(uint64_t, uint64_t, uint64_t *);
bool vive_cf_frame_transfer(uint64_t, uint64_t, uint64_t, uint64_t *);

/* Host projections used by the checked workers. */
bool ff_vive_cf_close_pool(uint64_t);
bool ff_vive_cf_close_ring(uint64_t);
bool ff_vive_cf_drop_entry(uint64_t);
bool ff_vive_cf_frame_move(uint64_t, uint64_t);
bool ff_vive_cf_frame_ref(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cf_has_ring(uint64_t, uint64_t *);
bool ff_vive_cf_new(uint64_t, uint64_t *);
bool ff_vive_cf_new_pool(uint64_t, uint64_t *);
bool ff_vive_cf_new_ring(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cf_nomem(uint64_t *);
bool ff_vive_cf_object(uint64_t, uint64_t *);
bool ff_vive_cf_object_alloc(uint64_t, uint64_t *);
bool ff_vive_cf_pool_get(uint64_t, uint64_t *);
bool ff_vive_cf_release(uint64_t);
bool ff_vive_cf_retain(uint64_t, uint64_t *);
bool ff_vive_cf_ring_count(uint64_t, uint64_t *);
bool ff_vive_cf_ring_peek(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cf_ring_read(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cf_ring_write(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cf_store_object(uint64_t, uint64_t);
bool ff_vive_cf_take(uint64_t, uint64_t *);
bool ff_vive_cf_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
