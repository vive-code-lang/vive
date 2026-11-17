/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_CACHE_H
#define FFMPEG_VIVE_URL_CACHE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_cache_close(uint64_t, uint64_t);
bool vive_url_cache_compare(uint64_t, uint64_t, uint64_t *);
bool vive_url_cache_open(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_url_cache_read(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_url_cache_seek(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cache_child_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_cache_child_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cache_discard(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cache_entry_alloc(uint64_t);
bool ff_vive_cache_entry_drop(uint64_t);
bool ff_vive_cache_entry_insert(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cache_extend(uint64_t, uint64_t);
bool ff_vive_cache_file_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_cache_file_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cache_file_write(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_cache_inner_close(uint64_t);
bool ff_vive_cache_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_cache_name_free(uint64_t);
bool ff_vive_cache_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cache_predecessor(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cache_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cache_statistic(uint64_t, uint64_t);
bool ff_vive_cache_store(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cache_temp(uint64_t, uint64_t *);
bool ff_vive_cache_temp_close(uint64_t);
bool ff_vive_cache_tree_free(uint64_t);
bool ff_vive_cache_unlink(uint64_t, uint64_t *);
#endif
