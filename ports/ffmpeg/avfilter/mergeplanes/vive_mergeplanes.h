/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MERGEPLANES_H
#define VIVE_MERGEPLANES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_merge_mapping(uint64_t mapping, uint64_t count, uint64_t i, uint64_t stream, uint64_t plane, uint64_t *source, uint64_t *channel);
bool vive_merge_candidate(uint64_t depth, uint64_t expected, uint64_t be, uint64_t needed_be, uint64_t planes, uint64_t components, uint64_t planar, uint64_t multi, uint64_t *eligible);
bool ff_vive_merge_current(uint64_t ctx, uint64_t i, uint64_t *src, uint64_t *plane);
bool ff_vive_merge_set_map(uint64_t ctx, uint64_t i, uint64_t src, uint64_t plane, uint64_t inputs);
bool ff_vive_merge_name(uint64_t i, uint64_t *address);
bool ff_vive_merge_append(uint64_t ctx, uint64_t address, uint64_t *status);
bool ff_vive_merge_message(uint64_t ctx, uint64_t reason);
bool vive_merge_init(uint64_t ctx, uint64_t planar, uint64_t components, uint64_t planes, uint64_t mapping, uint64_t nomem, uint64_t invalid, uint64_t *result);
bool ff_vive_merge_descriptor(uint64_t job, uint64_t i, uint64_t *depth, uint64_t *be, uint64_t *planes, uint64_t *components, uint64_t *planar);
bool ff_vive_merge_add_format(uint64_t job, uint64_t i, uint64_t *ret);
bool ff_vive_merge_ref_input(uint64_t job, uint64_t i, uint64_t *ret);
bool ff_vive_merge_add_output(uint64_t job, uint64_t *ret);
bool ff_vive_merge_ref_output(uint64_t job, uint64_t *ret);
bool vive_merge_formats(uint64_t job, uint64_t inputs, uint64_t expected, uint64_t needed_be, uint64_t outplanes, uint64_t outcomponents, uint64_t *result);
bool ff_vive_merge_begin(uint64_t job, uint64_t *status);
bool ff_vive_merge_bind_output(uint64_t job, uint64_t master, uint64_t *num, uint64_t *den);
bool ff_vive_merge_link_input(uint64_t job, uint64_t i, uint64_t *num, uint64_t *den);
bool ff_vive_merge_sync_input(uint64_t job, uint64_t i, uint64_t sync, uint64_t before, uint64_t after);
bool ff_vive_merge_config_map(uint64_t job, uint64_t dest, uint64_t *src, uint64_t *plane, uint64_t *count);
bool ff_vive_merge_slot(uint64_t job, uint64_t stream, uint64_t i, uint64_t *plane, uint64_t *step, uint64_t *offset, uint64_t *shift, uint64_t *depth);
bool ff_vive_merge_size(uint64_t job, uint64_t stream, uint64_t plane, uint64_t *width, uint64_t *height);
bool ff_vive_merge_set_size(uint64_t job, uint64_t p, uint64_t width, uint64_t height);
bool ff_vive_merge_report(uint64_t job, uint64_t why, uint64_t dst, uint64_t src, uint64_t plane, uint64_t a, uint64_t b);
bool ff_vive_merge_configure(uint64_t job, uint64_t *ret);
bool vive_merge_config(uint64_t job, uint64_t count, uint64_t planes, uint64_t stop, uint64_t invalid, uint64_t *result);
bool ff_vive_merge_borrow(uint64_t job, uint64_t i, uint64_t *status);
bool ff_vive_merge_allocate(uint64_t job, uint64_t *addr);
bool ff_vive_merge_timestamp(uint64_t job, uint64_t addr);
bool ff_vive_merge_project(uint64_t job, uint64_t stream, uint64_t plane);
bool ff_vive_merge_grid(uint64_t job, uint64_t i, uint64_t *low, uint64_t *width, uint64_t *rows, uint64_t *pitch);
bool ff_vive_merge_selected(uint64_t job, uint64_t plane, uint64_t *stream, uint64_t *physical, uint64_t *width, uint64_t *rows);
bool ff_vive_merge_copy_row(uint64_t job, uint64_t p, uint64_t y);
bool ff_vive_merge_send(uint64_t job, uint64_t addr, uint64_t *status);
bool ff_vive_merge_release(uint64_t addr);
bool vive_merge_row(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len, uint64_t *written);
bool vive_merge_frame(uint64_t job, uint64_t inputs, uint64_t planes, uint64_t nomem, uint64_t invalid, uint64_t *result);
bool vive_merge_rows_within(uint64_t offset,uint64_t capacity,uint64_t width,uint64_t rows,uint64_t stride,uint64_t *valid);
#endif
