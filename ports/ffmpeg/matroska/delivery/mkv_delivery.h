/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_DELIVERY_H
#define VIVE_MKV_DELIVERY_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_queue_push(uint64_t first, uint64_t last, uint64_t src, uint64_t oom,
                         uint64_t *front, uint64_t *back, uint64_t *status);
bool vive_mkv_queue_pop(uint64_t first, uint64_t last, uint64_t dst,
                        uint64_t *front, uint64_t *back, uint64_t *found);
bool vive_mkv_queue_clear(uint64_t first, uint64_t *empty);

bool vmqd_allocate(uint64_t *node);
bool vmqd_cancel(uint64_t node);
bool vmqd_ref(uint64_t src, uint64_t *status);
bool vmqd_move(uint64_t node, uint64_t src);
bool vmqd_link(uint64_t from, uint64_t to);
bool vmqd_take(uint64_t node, uint64_t dst, uint64_t *next);
bool vmqd_release(uint64_t node, uint64_t *next);
#endif
