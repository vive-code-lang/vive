/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AT_QUEUE_H
#define VIVE_AT_QUEUE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_at_acquire(uint64_t, uint64_t, uint64_t *);
bool ff_at_bind(uint64_t, uint64_t *);
bool ff_at_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_at_clean(uint64_t);
bool ff_at_close(uint64_t);
bool ff_at_count(uint64_t, uint64_t *, uint64_t *);
bool ff_at_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_at_current(uint64_t, uint64_t *);
bool ff_at_dispose_failed(uint64_t);
bool ff_at_encoding(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_at_fetch(uint64_t, uint64_t *, uint64_t *);
bool ff_at_flush(uint64_t);
bool ff_at_options(uint64_t, uint64_t *, uint64_t *);
bool ff_at_print(uint64_t, uint64_t);
bool ff_at_release_slot(uint64_t, uint64_t);
bool ff_at_slot(uint64_t, uint64_t, uint64_t *);
bool ff_at_start(uint64_t, uint64_t *);
bool ff_at_streams(uint64_t, uint64_t *, uint64_t *);
bool ff_at_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_at_uid(uint64_t, uint64_t, uint64_t *);
bool vive_at_close(uint64_t x0, uint64_t *result);
bool vive_at_consumed(uint64_t x0, uint64_t x1);
bool vive_at_index(const uint8_t *p0, size_t n0, uint64_t *result);
bool vive_at_open(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_at_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
#endif
