/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_LISTING_H
#define VIVE_OPT_LISTING_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_ff_list_show(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_list_number_label(uint64_t, uint64_t, uint64_t *);
bool vive_ff_list_append(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_list_next(uint64_t, uint64_t, uint64_t *);
bool ff_vive_list_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_list_bits(uint64_t, uint64_t *);
bool ff_vive_list_default_text(uint64_t, uint64_t *);
bool ff_vive_list_array_text(uint64_t, uint64_t *);
bool ff_vive_list_same(uint64_t, uint64_t, uint64_t *);
bool ff_vive_list_typename(uint64_t, uint64_t *);
bool ff_vive_list_classname(uint64_t, uint64_t *);
bool ff_vive_list_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_list_duplicate(uint64_t, uint64_t *);
bool ff_vive_list_release(uint64_t);
bool ff_vive_list_query(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_list_count(uint64_t, uint64_t *);
#define FF_LIST_FIELD(name) bool ff_vive_list_read_##name(uint64_t, uint64_t *)
FF_LIST_FIELD(kind);
FF_LIST_FIELD(attrs);
FF_LIST_FIELD(name);
FF_LIST_FIELD(unit);
FF_LIST_FIELD(help);
#undef FF_LIST_FIELD
bool ff_vive_list_endpoint(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_list_free_ranges(uint64_t);
bool ff_vive_list_literal(uint64_t, uint64_t);
bool ff_vive_list_string(uint64_t, uint64_t, uint64_t);
bool ff_vive_list_name(uint64_t, uint64_t, uint64_t);
bool ff_vive_list_letters(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#define FF_LIST_LOGGER(op) bool ff_vive_list_##op(uint64_t, uint64_t)
FF_LIST_LOGGER(signed);
FF_LIST_LOGGER(decimal);
FF_LIST_LOGGER(hex);
FF_LIST_LOGGER(aligned);
FF_LIST_LOGGER(rational);
FF_LIST_LOGGER(bool);
FF_LIST_LOGGER(duration);
FF_LIST_LOGGER(pixel);
FF_LIST_LOGGER(sample);
#undef FF_LIST_LOGGER
#endif
