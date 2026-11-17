/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OPT_MAP_H
#define VIVE_FFMPEG_OPT_MAP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_optmap_clear(uint64_t slot, uint64_t *cleared);
bool vive_optmap_set_text(uint64_t slot, uint64_t text, uint64_t *status);
bool vive_optmap_same_slot(uint64_t slot, uint64_t from_slot, uint64_t *same);
bool vive_optmap_replace(uint64_t slot, uint64_t source, uint64_t from_slot, uint64_t *status);
bool vive_optmap_get(uint64_t slot, uint64_t from_slot, uint64_t *status);
bool vive_optmap_format(uint64_t map, uint64_t out, uint64_t flags, uint64_t *status);
bool vive_optmap_text_equal(const uint8_t *a, size_t a_size, const uint8_t *b, size_t b_size, uint64_t *matches);
bool vive_optmap_is_default(uint64_t map, uint64_t text, uint64_t *status);
bool vive_optmap_apply(uint64_t state, uint64_t owner, uint64_t missing, uint64_t *status);

#endif
bool vive_optmap_load(uint64_t slot, uint64_t *value);
bool vive_optmap_store(uint64_t slot, uint64_t value);
bool vive_optmap_exchange(uint64_t slot, uint64_t value, uint64_t *old);
bool vive_optmap_free(uint64_t value);
bool vive_optmap_parse(uint64_t text, uint64_t *map, uint64_t *code);
bool vive_optmap_copy(uint64_t dest, uint64_t source, uint64_t flags, uint64_t *map, uint64_t *code);
bool vive_optmap_null_text(uint64_t out);
bool vive_optmap_stringify(uint64_t map, uint64_t out, uint64_t *status);
bool vive_optmap_next(uint64_t map, uint64_t previous, uint64_t *entry);
bool vive_optmap_same_field(uint64_t a, uint64_t b, uint64_t field, uint64_t *same);
bool vive_optmap_resolve(uint64_t state, uint64_t entry, uint64_t *slot, uint64_t *current, uint64_t *count, uint64_t *code);
bool vive_optmap_array_item(uint64_t base, uint64_t index, uint64_t *slot, uint64_t *current);
bool vive_optmap_assign(uint64_t state, uint64_t entry, uint64_t *code);
bool vive_optmap_remember(uint64_t map, uint64_t entry, uint64_t flags, uint64_t *next, uint64_t *code);
bool vive_optmap_log(uint64_t state, uint64_t entry);
#endif
