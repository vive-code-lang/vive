/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DICT_H
#define VIVE_FFMPEG_DICT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "dict_text.h"
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_dict_key(const uint8_t *candidate, size_t size, const uint8_t *key, size_t key_size,
                   uint64_t flags, uint64_t *matched);
bool vive_dict_count(uint64_t dictionary, uint64_t *count);
bool vive_dict_iter(uint64_t dictionary, uint64_t previous, uint64_t width, uint64_t *entry);
bool vive_dict_find(uint64_t dictionary, uint64_t key, uint64_t previous,
                    uint64_t width, uint64_t flags, uint64_t *entry);
bool vive_dict_copy_bytes(const uint8_t *src, size_t size, uint8_t *dst, size_t room, uint64_t *written);
bool vive_dict_set(uint64_t owner, uint64_t dictionary, uint64_t key, uint64_t value,
                   uint64_t flags, uint64_t width, uint64_t *status);
bool vive_dict_copy(uint64_t owner, uint64_t source, uint64_t flags, uint64_t *status);
bool vive_dict_integer(uint8_t *dst, size_t size, uint64_t value, uint64_t flags, uint64_t *adapted);
bool vive_dict_clear(uint64_t owner, uint64_t width, uint64_t *cleared);
#endif
bool vive_dict_fields(uint64_t dictionary, uint64_t *base, uint64_t *count);
bool vive_dict_candidate(uint64_t dictionary, uint64_t index, uint64_t *key);
bool vive_dict_spelling_step(uint64_t left, uint64_t right, uint64_t *letters,
                             uint64_t *next_left, uint64_t *next_right);
bool vive_dict_dup(uint64_t source, uint64_t *ptr);
bool vive_dict_release(uint64_t ptr);
bool vive_dict_table(uint64_t owner, uint64_t *dictionary);
bool vive_dict_create(uint64_t owner, uint64_t *dictionary);
bool vive_dict_dispose(uint64_t owner, uint64_t dictionary);
bool vive_dict_reserve(uint64_t dictionary, uint64_t count);
bool vive_dict_detach(uint64_t dictionary, uint64_t entry, uint64_t last, uint64_t *key, uint64_t *value);
bool vive_dict_install(uint64_t dictionary, uint64_t index, uint64_t count, uint64_t key, uint64_t value);
bool vive_dict_value(uint64_t entry, uint64_t *ptr);
bool vive_dict_equal(uint64_t a, uint64_t b, uint64_t *same);
bool vive_dict_len(uint64_t text, uint64_t *size);
bool vive_dict_resize_value(uint64_t entry, uint64_t size);
bool vive_dict_copy_one(uint64_t owner, uint64_t source, uint64_t index, uint64_t flags, uint64_t *result);
bool vive_dict_suffix(uint64_t entry, uint64_t at, uint64_t source, uint64_t size);
#endif
