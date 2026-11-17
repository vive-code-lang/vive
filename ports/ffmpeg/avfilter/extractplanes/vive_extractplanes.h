/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EXTRACTPLANES_H
#define VIVE_EXTRACTPLANES_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_extract_query(uint64_t ctx, uint64_t inputs, uint64_t attached, uint64_t outputs, uint64_t again, uint64_t *code);
bool vive_extract_init(uint64_t ctx, uint64_t alpha, uint64_t requested, uint64_t nomem, uint64_t *status);
bool vive_extract_input(uint64_t ctx, uint64_t requested, uint64_t rgb, uint64_t alpha, uint64_t count, uint64_t planar, uint64_t depth, uint64_t bits, uint64_t invalid, uint64_t *result);
bool vive_extract_dimensions(uint64_t plane, uint64_t w, uint64_t h, uint64_t sx, uint64_t sy, uint64_t *ow, uint64_t *oh);
bool vive_extract_activate(uint64_t job, uint64_t outputs, uint64_t nomem, uint64_t invalid, uint64_t idle, uint64_t *result);
bool vive_extract_packed(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint64_t count, uint64_t step, uint64_t unit, uint64_t component);
bool vive_extract_planar(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len);
bool vive_extract_rows_within(uint64_t offset, uint64_t capacity, uint64_t width, uint64_t rows, uint64_t stride, uint64_t *valid);

bool ff_vive_extract_candidate(uint64_t raw, uint64_t i, uint64_t *depth, uint64_t *be);
bool ff_vive_extract_formats_input(uint64_t raw, uint64_t be, uint64_t *code);
bool ff_vive_extract_formats_alpha(uint64_t raw, uint64_t *code);
bool ff_vive_extract_formats_output(uint64_t raw, uint64_t i, uint64_t token, uint64_t *code);
bool ff_vive_extract_alpha_init(uint64_t raw, uint64_t mask, uint64_t index);
bool ff_vive_extract_name(uint64_t raw, uint64_t *address);
bool ff_vive_extract_append(uint64_t raw, uint64_t plane, uint64_t name, uint64_t *code);
bool ff_vive_extract_layout(uint64_t raw, uint64_t unit, uint64_t step, uint64_t packed, uint64_t *code);
bool ff_vive_extract_rgba(uint64_t raw, uint64_t *map);
bool ff_vive_extract_map(uint64_t raw, uint64_t i, uint64_t *old);
bool ff_vive_extract_set_map(uint64_t raw, uint64_t i, uint64_t physical);
bool ff_vive_extract_unavailable(uint64_t raw);
bool ff_vive_extract_status(uint64_t raw, uint64_t i, uint64_t *status);
bool ff_vive_extract_backward(uint64_t raw, uint64_t status);
bool ff_vive_extract_take(uint64_t raw, uint64_t *input, uint64_t *code);
bool ff_vive_extract_ack(uint64_t raw, uint64_t *set, uint64_t *code, uint64_t *pts);
bool ff_vive_extract_forward_status(uint64_t raw, uint64_t i, uint64_t status, uint64_t pts);
bool ff_vive_extract_wanted(uint64_t raw, uint64_t i, uint64_t *yes);
bool ff_vive_extract_request(uint64_t raw);
bool ff_vive_extract_new(uint64_t raw, uint64_t i, uint64_t *output);
bool ff_vive_extract_properties(uint64_t dst, uint64_t src, uint64_t *status);
bool ff_vive_extract_range(uint64_t dst);
bool ff_vive_extract_project(uint64_t raw, uint64_t i, uint64_t *plane, uint64_t *height, uint64_t *packed, uint64_t *components);
bool ff_vive_extract_view(uint64_t raw, uint64_t i, uint64_t *low, uint64_t *width, uint64_t *rows, uint64_t *pitch);
bool ff_vive_extract_copy_packed(uint64_t raw, uint64_t i, uint64_t plane, uint64_t y);
bool ff_vive_extract_copy_planar(uint64_t raw, uint64_t i, uint64_t plane, uint64_t y);
bool ff_vive_extract_free(uint64_t raw);
bool ff_vive_extract_send(uint64_t raw, uint64_t i, uint64_t output, uint64_t *code);
#endif
