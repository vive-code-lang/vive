/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_OPTION_STRING_H
#define VIVE_AVUTIL_OPTION_STRING_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_option_key_span(const uint8_t *text, size_t n, const uint8_t *keys, size_t nk, uint64_t at,
                          uint64_t *begin, uint64_t *end, uint64_t *after, uint64_t *present);
bool vive_option_shorthand_limit(const uint8_t *src, size_t size, const uint8_t *seps, size_t n,
                                 uint64_t maximum, uint64_t *limit);
bool vive_option_set_input(uint64_t state, uint64_t legacy, uint64_t missing, uint64_t *status);
bool vive_option_preserve(uint64_t state, uint64_t first, uint64_t enabled, uint64_t *status);
bool vive_option_read_at(uint64_t state, const uint8_t *text, size_t n, const uint8_t *keys, size_t nk,
                         uint64_t pos, uint64_t flags, uint64_t legacy, uint64_t *key, uint64_t *value,
                         uint64_t *after, uint64_t *status);
bool vive_option_copy_text(const uint8_t *src, size_t size, uint8_t *dst, size_t room);
bool vive_option_key_value(uint64_t state, const uint8_t *text, size_t n, const uint8_t *keys, size_t nk,
                           uint64_t flags, uint64_t key_slot, uint64_t val_slot, uint64_t *status);
bool vive_option_set_text(uint64_t state, uint64_t size, uint64_t legacy, uint64_t missing, uint64_t *status);
#endif
size_t ff_vive_optstr_dict_extent(void);
bool vive_optstr_live_string(uint64_t state, uint64_t kind, uint64_t index, uint64_t *length, uint64_t *live);
bool vive_optstr_save_string(uint64_t state, uint64_t kind, uint64_t index, uint64_t length);
bool vive_optstr_names(uint64_t state, uint64_t first, uint64_t *count, uint64_t *table_live, uint64_t *names_live);
bool vive_optstr_save_table(uint64_t state, uint64_t first, uint64_t count);
bool vive_optstr_pop_block(uint64_t state, uint64_t *block);
bool vive_optstr_read_fresh(uint64_t state, uint64_t pos, uint64_t flags, uint64_t legacy,
                            uint64_t *key, uint64_t *value, uint64_t *after, uint64_t *code);
bool vive_optstr_apply_input(uint64_t state, uint64_t legacy, uint64_t missing, uint64_t *status);
bool vive_optstr_key_alloc(uint64_t state, uint64_t begin, uint64_t end, uint64_t *raw);
bool vive_optstr_token(uint64_t state, uint64_t at, uint64_t kind, uint64_t *raw, uint64_t *next, uint64_t *nonempty);
bool vive_optstr_free(uint64_t raw);
bool vive_optstr_publish(uint64_t state, uint64_t next, uint64_t key, uint64_t value);
bool vive_optstr_shorthand(uint64_t state, uint64_t index, uint64_t *key);
bool vive_optstr_assign(uint64_t state, uint64_t key, uint64_t value, uint64_t search,
                        uint64_t after, uint64_t first, uint64_t enabled, uint64_t *status);
bool vive_optstr_report(uint64_t state, uint64_t event, uint64_t at, uint64_t key, uint64_t value, uint64_t status);
#endif
