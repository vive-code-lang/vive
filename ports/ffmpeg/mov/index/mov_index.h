/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MOV_INDEX_H
#define VIVE_MOV_INDEX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mov_index_bounded_count(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_index_table(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mov_index_fill(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *);

bool ff_vive_mov_index_read(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mov_index_describe(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mov_index_replace(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mov_index_rows(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mov_index_count(uint64_t, uint64_t);
bool ff_vive_mov_index_absent(uint64_t);
bool ff_vive_mov_index_headers(uint64_t);
bool ff_vive_mov_index_log(uint64_t, uint64_t, uint64_t);
#endif
