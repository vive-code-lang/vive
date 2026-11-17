/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_DEFAULTS_H
#define VIVE_OPT_DEFAULTS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_ff_opt_default_selected(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_opt_defaults(uint64_t, uint64_t, uint64_t);
bool ff_vive_defaults_next(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_defaults_raw(uint64_t, uint64_t *);
bool ff_vive_defaults_text(uint64_t, uint64_t *);
bool ff_vive_defaults_array(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_defaults_set_array(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_defaults_number(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_defaults_rational(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_defaults_unknown(uint64_t, uint64_t);
#define VIVE_DEFAULT_DECL(NAME) bool ff_vive_defaults_##NAME(uint64_t, uint64_t, uint64_t, uint64_t)
VIVE_DEFAULT_DECL(string);
VIVE_DEFAULT_DECL(binary);
VIVE_DEFAULT_DECL(dictionary);
VIVE_DEFAULT_DECL(image);
VIVE_DEFAULT_DECL(rate);
VIVE_DEFAULT_DECL(color);
VIVE_DEFAULT_DECL(layout);
#undef VIVE_DEFAULT_DECL
bool vive_ff_opt_value_bytes(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_ff_av_opt_is_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_descriptor(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_integer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_pointer(uint64_t, uint64_t *);
bool ff_vive_compare_word32(uint64_t, uint64_t *);
bool ff_vive_compare_word64(uint64_t, uint64_t *);
bool ff_vive_compare_pair(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_blob(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_length(uint64_t, uint64_t *);
bool ff_vive_compare_string(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_none(uint64_t, uint64_t *);
bool ff_vive_compare_decode_binary(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_memory(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_free(uint64_t);
bool ff_vive_compare_array(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_map(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_channel_parse(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_channel_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vive_compare_channel_drop(uint64_t);
bool ff_vive_compare_size(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_compare_rate(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_compare_color(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_compare_unknown(uint64_t, uint64_t);
#endif
