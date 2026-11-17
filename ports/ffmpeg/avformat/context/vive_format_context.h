/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_CONTEXT_H
#define VIVE_FORMAT_CONTEXT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_format_name(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_child(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_class_next(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_format_group_class_next(uint64_t, uint64_t *, uint64_t *);
bool vive_format_group_child(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_context_create(uint64_t *);
bool vive_format_stream_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_group_create(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_group_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_disposition(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_category(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_format_io_policy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_format_class_entry(uint64_t state, uint64_t cursor, uint64_t *present, uint64_t *next, uint64_t *class_address);
bool ff_vive_format_group_class(uint64_t kind, uint64_t *result);
bool ff_vive_format_context_alloc(uint64_t *out);
bool ff_vive_format_context_packet(uint64_t address, uint64_t which, uint64_t *present);
bool ff_vive_format_context_free(uint64_t address);
bool ff_vive_format_stream_limit(uint64_t address);
bool ff_vive_format_stream_slot(uint64_t address, uint64_t *room);
bool ff_vive_format_stream_alloc(uint64_t *out);
bool ff_vive_format_stream_parameters(uint64_t address, uint64_t *present);
bool ff_vive_format_stream_packet(uint64_t ctx, uint64_t address, uint64_t *present);
bool ff_vive_format_stream_decoder(uint64_t address, uint64_t *present);
bool ff_vive_format_stream_info(uint64_t address, uint64_t *present);
bool ff_vive_format_stream_timing(uint64_t address, uint64_t current);
bool ff_vive_format_stream_commit(uint64_t ctx, uint64_t address);
bool ff_vive_format_stream_free(uint64_t address);
bool ff_vive_format_group_slot(uint64_t ctx, uint64_t *present);
bool ff_vive_format_group_alloc(uint64_t type, uint64_t *out);
bool ff_vive_format_group_parameter(uint64_t address, uint64_t kind, uint64_t *present);
bool ff_vive_format_group_type(uint64_t address, uint64_t kind);
bool ff_vive_format_group_options(uint64_t address, uint64_t opts, uint64_t *status);
bool ff_vive_format_group_commit(uint64_t ctx, uint64_t address);
bool ff_vive_format_group_free(uint64_t address);
bool ff_vive_format_group_stream_index(uint64_t address, uint64_t index, uint64_t *out);
bool ff_vive_format_group_append_stream(uint64_t address, uint64_t stream, uint64_t *status);
bool ff_vive_format_option_row(uint64_t index, uint64_t *name, uint64_t *type, uint64_t *unit, uint64_t *value);
bool ff_vive_format_strings_equal(uint64_t a, uint64_t b, uint64_t *equal);
#endif
