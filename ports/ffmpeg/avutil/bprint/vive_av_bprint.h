/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV_BPRINT_H
#define VIVE_AV_BPRINT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bp_fill_span(uint8_t *, size_t, uint64_t);
bool vive_bp_copy_span(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_bp_move_span(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_bp_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_bp_chars(uint64_t, uint64_t, uint64_t);
bool vive_bp_append(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_bp_buffer(uint64_t, uint64_t, uint64_t *);
bool vive_bp_clear(uint64_t);
bool vive_bp_finish(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_bp_format(uint64_t, uint64_t);
bool vive_bp_strftime(uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
bool vive_bp_escape(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                    uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_bp_escape_string(uint64_t, uint64_t, uint64_t,
                           const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);

bool ff_vive_bp_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_bp_begin(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_bp_resize(uint64_t, uint64_t, uint64_t);
bool ff_vive_bp_set_length(uint64_t, uint64_t);
bool ff_vive_bp_set_size(uint64_t, uint64_t);
bool ff_vive_bp_store_byte(uint64_t, uint64_t, uint64_t);
bool ff_vive_bp_fill_at(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_bp_copy_at(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_bp_copy_live(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_bp_detach(uint64_t, uint64_t *);
bool ff_vive_bp_realloc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_bp_dup(uint64_t, uint64_t, uint64_t *);
bool ff_vive_bp_free(uint64_t);
bool ff_vive_bp_cbyte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_bp_vsnprintf(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_bp_strftime(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_bp_strftime_scratch(uint64_t, uint8_t *, size_t, uint64_t *);
#endif
