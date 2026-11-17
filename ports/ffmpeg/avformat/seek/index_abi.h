/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SEEK_INDEX_ABI_H
#define VIVE_FFMPEG_SEEK_INDEX_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_seek_ix_mark(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_seek_ix_existing(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_seek_ix_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_seek_ix_open_slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_seek_ix_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_seek_ix_copy(uint64_t, uint64_t, uint64_t);
bool vive_seek_index_find(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_index_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_index_reduce(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_seek_index_entry(uint64_t, uint64_t);
#endif
