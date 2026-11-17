/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_FIFO_H
#define VIVE_AVUTIL_FIFO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fifo_init(uint64_t width, uint64_t *limit);
bool vive_fifo_levels(uint64_t cap, uint64_t head, uint64_t tail, uint64_t empty, uint64_t *used, uint64_t *free);
bool vive_fifo_growth(uint64_t capacity, uint64_t used, uint64_t limit, uint64_t flags, uint64_t request, uint64_t *inc);
bool vive_fifo_capacity(uint64_t old, uint64_t inc, uint64_t max, uint64_t *capacity);
bool vive_fifo_relocate(uint8_t *data, size_t bytes, uint64_t width, uint64_t old, uint64_t next, uint64_t head,
                        uint64_t tail, uint64_t empty, uint64_t *new_tail);
bool vive_fifo_write_data(const uint8_t *src, size_t bytes, uint8_t *ring, size_t ring_bytes, uint64_t width,
                          uint64_t capacity, uint64_t tail, uint64_t used, uint64_t count, uint64_t *new_tail);
bool vive_fifo_peek_data(const uint8_t *ring, size_t ring_bytes, uint8_t *dst, size_t bytes, uint64_t width,
                         uint64_t capacity, uint64_t head, uint64_t used, uint64_t skip, uint64_t count, uint64_t *end);
bool vive_fifo_internal_data(uint8_t *ring, size_t ring_bytes, uint64_t width, uint64_t capacity,
                             uint64_t head, uint64_t tail, uint64_t used, uint64_t skip, uint64_t count,
                             uint64_t buffer_offset, uint64_t writing, uint64_t *result);
bool vive_fifo_drain(uint64_t capacity, uint64_t head, uint64_t used, uint64_t count, uint64_t *new_head);
bool vive_fifo_callback(uint64_t context, uint64_t width, uint64_t capacity, uint64_t head, uint64_t tail, uint64_t used,
                        uint64_t skip, uint64_t count, uint64_t writing, uint64_t *done, uint64_t *status, uint64_t *end);
bool ff_vive_fifo_call(uint64_t context, uint64_t offset, uint64_t offer, uint64_t *done, uint64_t *status,
                    uint64_t *capacity);

#endif
