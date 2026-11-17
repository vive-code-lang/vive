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
#endif
