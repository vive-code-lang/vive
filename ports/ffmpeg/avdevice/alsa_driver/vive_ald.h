/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALD_H
#define VIVE_ALD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_ald_allocate(uint64_t, uint64_t *);
bool ff_ald_append(uint64_t, uint64_t *);
bool ff_ald_apply(uint64_t, uint64_t *);
bool ff_ald_apply_step(uint64_t, uint64_t, uint64_t *);
bool ff_ald_buffer_max(uint64_t, uint64_t *, uint64_t *);
bool ff_ald_clear(uint64_t);
bool ff_ald_close(uint64_t);
bool ff_ald_drain(uint64_t);
bool ff_ald_grow(uint64_t, uint64_t, uint64_t *);
bool ff_ald_hint(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_ald_hints(uint64_t, uint64_t *);
bool ff_ald_hw_free(uint64_t);
bool ff_ald_matrix(uint64_t, uint64_t *);
bool ff_ald_mode(uint64_t, uint64_t *);
bool ff_ald_open(uint64_t, uint64_t *);
bool ff_ald_params(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_ald_period_min(uint64_t, uint64_t *, uint64_t *);
bool ff_ald_publish(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ald_release_hints(uint64_t);
bool ff_ald_reorder_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_ald_restart(uint64_t, uint64_t *);
bool ff_ald_rollback(uint64_t);
bool ff_ald_set_buffer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_ald_set_period(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ald_close(uint64_t x0, uint64_t *result);
bool vive_ald_description(const uint8_t *p0, size_t n0, uint64_t *result);
bool vive_ald_frame_size(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_ald_list(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_ald_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_ald_recover(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_ald_reorder(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4);
bool vive_ald_reserve(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
