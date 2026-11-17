/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVMEMORY_H
#define VIVE_AVMEMORY_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool ff_vmem_limit(uint64_t *);
bool ff_vmem_raw(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vmem_request(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vmem_release(uint64_t);
bool ff_vmem_paint(uint64_t, uint64_t, uint64_t);
bool ff_vmem_transfer(uint64_t, uint64_t, uint64_t);
bool ff_vmem_get_slot(uint64_t, uint64_t *);
bool ff_vmem_put_slot(uint64_t, uint64_t);
bool ff_vmem_put_count(uint64_t, uint64_t);
bool ff_vmem_get_count(uint64_t, uint64_t *);
bool ff_vmem_put_capacity(uint64_t, uint64_t);
bool vive_avmem_fill(uint8_t *, size_t, uint64_t);
bool vive_avmem_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_avmem_product(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_zeroed(uint64_t, uint64_t *);
bool vive_avmem_array(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_drop_slot(uint64_t);
bool vive_avmem_resize_slot(uint64_t, uint64_t, uint64_t *);
bool vive_avmem_resize_array_slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_clone(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_fast(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avmem_append(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
