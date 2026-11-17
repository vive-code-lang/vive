/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_ARRAYS_H
#define VIVE_OPT_ARRAYS_H
#include <stdint.h>
#include <stdbool.h>

bool vive_ff_arr_pod(uint64_t kind, uint64_t *yes);
bool vive_ff_arr_object_copy(uint64_t dst, uint64_t src, uint64_t *status);
bool vive_ff_arr_object_free(uint64_t object);
bool vive_ff_arr_from_text(uint64_t object, uint64_t target, uint64_t descriptor, uint64_t input,
                           uint64_t field, uint64_t *status);
bool vive_ff_arr_to_text(uint64_t descriptor, uint64_t field, uint64_t buf, uint64_t limit,
                         uint64_t *status, uint64_t *result);
bool vive_ff_arr_size(uint64_t object, uint64_t name, uint64_t flags, uint64_t missing,
                      uint64_t *status, uint64_t *result);
bool vive_ff_arr_get(uint64_t object, uint64_t name, uint64_t flags, uint64_t start,
                     uint64_t count, uint64_t out_type, uint64_t out, uint64_t buf,
                     uint64_t missing, uint64_t unsupported, uint64_t *status);
bool vive_ff_arr_set(uint64_t object, uint64_t name, uint64_t flags, uint64_t start,
                     uint64_t count, uint64_t in_type, uint64_t input, uint64_t unsupported,
                     uint64_t *status);

bool ff_vive_arr_pointer(uint64_t field, uint64_t *value);
bool ff_vive_arr_put_pointer(uint64_t field, uint64_t value);
bool ff_vive_arr_field(uint64_t field, uint64_t *data, uint64_t *count);
bool ff_vive_arr_put_array(uint64_t field, uint64_t data, uint64_t count);
bool ff_vive_arr_binary(uint64_t field, uint64_t *data, uint64_t *size);
bool ff_vive_arr_put_binary(uint64_t field, uint64_t data, uint64_t size);
bool ff_vive_arr_stride(uint64_t type, uint64_t *size);
bool ff_vive_arr_limits(uint64_t option, uint64_t *low, uint64_t *high, uint64_t *sep);
bool ff_vive_arr_properties(uint64_t option, uint64_t *kind, uint64_t *offset);
bool ff_vive_arr_next(uint64_t object, uint64_t previous, uint64_t *option);
bool ff_vive_arr_allocate(uint64_t count, uint64_t size, uint64_t *data);
bool ff_vive_arr_resize(uint64_t data, uint64_t count, uint64_t size, uint64_t *grown);
bool ff_vive_arr_release(uint64_t data);
bool ff_vive_arr_move(uint64_t dst, uint64_t src, uint64_t size);
bool ff_vive_arr_zero(uint64_t dst, uint64_t size);
bool ff_vive_arr_strdup(uint64_t text, uint64_t *data);
bool ff_vive_arr_memdup(uint64_t data, uint64_t size, uint64_t *copy);
bool ff_vive_arr_dict_free(uint64_t dst);
bool ff_vive_arr_dict_copy(uint64_t dst, uint64_t src, uint64_t *status);
bool ff_vive_arr_layout_free(uint64_t field);
bool ff_vive_arr_layout_map(uint64_t field, uint64_t *map);
bool ff_vive_arr_layout_copy(uint64_t dst, uint64_t src, uint64_t *status);
bool ff_vive_arr_unhandled(uint64_t object, uint64_t kind);
bool ff_vive_arr_lookup(uint64_t object, uint64_t name, uint64_t flags,
                        uint64_t *option, uint64_t *target);
bool ff_vive_arr_prepare(uint64_t object, uint64_t name, uint64_t flags, uint64_t *code,
                         uint64_t *option, uint64_t *target, uint64_t *field);

bool ff_vive_arr_length(uint64_t data, uint64_t *size);
bool ff_vive_arr_octet(uint64_t data, uint64_t *byte);
bool ff_vive_arr_put_octet(uint64_t data, uint64_t byte);
bool ff_vive_arr_set_elem(uint64_t object, uint64_t target, uint64_t option,
                          uint64_t text, uint64_t field, uint64_t *code);
bool ff_vive_arr_get_elem(uint64_t option, uint64_t field, uint64_t flags, uint64_t buf,
                          uint64_t *code, uint64_t *text, uint64_t *owns);
bool ff_vive_arr_report_count(uint64_t object, uint64_t option, uint64_t limit, uint64_t large);

bool ff_vive_arr_load32(uint64_t field, uint64_t *value);
bool ff_vive_arr_load64(uint64_t field, uint64_t *value);
bool ff_vive_arr_rational(uint64_t field, uint64_t *n, uint64_t *d);
bool ff_vive_arr_store64(uint64_t field, uint64_t raw);
bool ff_vive_arr_put_q(uint64_t field, uint64_t n, uint64_t d);
bool ff_vive_arr_to_q(uint64_t raw, uint64_t *n, uint64_t *d);
bool ff_vive_arr_read_num(uint64_t option, uint64_t field, uint64_t *code, uint64_t *raw,
                          uint64_t *divisor, uint64_t *integer);
bool ff_vive_arr_write_num(uint64_t object, uint64_t option, uint64_t field, uint64_t raw,
                           uint64_t den, uint64_t integer, uint64_t *code);
bool ff_vive_arr_bounds(uint64_t option, uint64_t *low, uint64_t *high);
bool ff_vive_arr_range_error(uint64_t object, uint64_t option, uint64_t index, uint64_t raw);
#endif
