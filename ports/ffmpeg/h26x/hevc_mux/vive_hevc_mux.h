/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_MUX_H
#define VIVE_HEVC_MUX_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include "vive_hevc_mux_parameters.h"

bool ff_vive_hmux_init(uint64_t job, uint64_t version, uint64_t width, uint64_t compatibility, uint64_t constraints, uint64_t segment);
bool ff_vive_hmux_profile(uint64_t job, uint64_t space, uint64_t tier, uint64_t id, uint64_t compatibility, uint64_t constraints, uint64_t level);
bool ff_vive_hmux_layout(uint64_t job, uint64_t segment, uint64_t parallel, uint64_t chroma, uint64_t luma, uint64_t depth, uint64_t rate, uint64_t constant, uint64_t layers, uint64_t nested, uint64_t width);
bool ff_vive_hmux_arrays(uint64_t job, uint64_t flags, uint64_t *status);
bool ff_vive_hmux_open_unit(uint64_t job, uint64_t pos, uint64_t length, uint64_t header_bits,
                           uint64_t *status, uint64_t *wire);
bool ff_vive_hmux_release_unit(uint64_t job);
bool ff_vive_hmux_alpha(uint64_t job, uint64_t *layer);
bool ff_vive_hmux_reserve(uint64_t job, uint64_t slot, uint64_t *status, uint64_t *at);
bool ff_vive_hmux_store(uint64_t job, uint64_t group, uint64_t at, uint64_t index, uint64_t size, uint64_t layer);
bool ff_vive_hmux_install(uint64_t job, uint64_t group, uint64_t kind, uint64_t complete);
bool ff_vive_hmux_vps(uint64_t job, uint64_t group, uint64_t at, uint64_t *status);
bool ff_vive_hmux_sps(uint64_t job, uint64_t group, uint64_t at, uint64_t *status);
bool ff_vive_hmux_pps(uint64_t job, uint64_t group, uint64_t at, uint64_t *status);
bool ff_vive_hmux_release_group(uint64_t job, uint64_t group);
bool ff_vive_hmux_write(uint64_t job, uint64_t flags, uint64_t *status);
bool ff_vive_hmux_normalize(uint64_t job, uint64_t *status);
bool ff_vive_hmux_visit(uint64_t job, uint64_t flags, uint64_t collect, uint64_t *status, uint64_t *count);
bool ff_vive_hmux_release_input(uint64_t job);
bool ff_vive_hmux_passthrough(uint64_t job, uint64_t *status);
bool ff_vive_hmux_write_unit(uint64_t job, uint64_t index, uint64_t size);
bool ff_vive_hmux_dyn_open(uint64_t job, uint64_t *status);
bool ff_vive_hmux_package(uint64_t job, uint64_t filter, uint64_t *status);
bool ff_vive_hmux_dyn_abort(uint64_t job);
bool ff_vive_hmux_dyn_close(uint64_t job);
bool ff_vive_hmux_invalid(uint64_t *status);
bool vive_hevc_mux_group(uint64_t declared, uint64_t *group);
bool vive_hevc_mux_units(const uint8_t *src, size_t length, uint64_t job, uint64_t flags, uint64_t collect, uint64_t *status, uint64_t *filtered);
bool vive_hevc_mux_arrays(const uint8_t *src, size_t readable, uint64_t job, uint64_t flags,
                          uint64_t length, uint64_t limit, uint64_t *status);
bool vive_hevc_mux_configuration(const uint8_t *src, size_t length, uint64_t job, uint64_t flags, uint64_t *status);
bool vive_hevc_mux_sample(uint64_t job, uint64_t filter, uint64_t *status, uint64_t *filtered);
bool vive_hevc_mux_sample_buffer(uint64_t job, uint64_t filter, uint64_t *status);
bool ff_vive_hmux_get_profile(uint64_t job, uint64_t *space, uint64_t *tier, uint64_t *profile, uint64_t *compat, uint64_t *constraints, uint64_t *level);
bool ff_vive_hmux_get_layout(uint64_t job, uint64_t *segment, uint64_t *parallel, uint64_t *chroma, uint64_t *luma, uint64_t *depth, uint64_t *layers, uint64_t *nested, uint64_t *width);
bool ff_vive_hmux_set_writer(uint64_t job, uint64_t version, uint64_t segment, uint64_t parallel, uint64_t rate, uint64_t constant);
bool ff_vive_hmux_group_size(uint64_t job, uint64_t group, uint64_t *size);
bool ff_vive_hmux_group_fields(uint64_t job, uint64_t group, uint64_t *complete, uint64_t *kind);
bool ff_vive_hmux_unit_fields(uint64_t job, uint64_t group, uint64_t index, uint64_t *layer, uint64_t *size);
bool ff_vive_hmux_save_count(uint64_t job, uint64_t group, uint64_t n);
bool ff_vive_hmux_count(uint64_t job, uint64_t group, uint64_t *n);
bool ff_vive_hmux_trace(uint64_t job, uint64_t layered, uint64_t groups);
bool ff_vive_hmux_trace_group(uint64_t job, uint64_t group, uint64_t order, uint64_t n);
bool ff_vive_hmux_trace_unit(uint64_t job, uint64_t group, uint64_t order, uint64_t index);
bool ff_vive_hmux_w8(uint64_t job, uint64_t value);
bool ff_vive_hmux_w16(uint64_t job, uint64_t value);
bool ff_vive_hmux_w32(uint64_t job, uint64_t value);
bool ff_vive_hmux_payload(uint64_t job, uint64_t group, uint64_t index);
bool vive_hevc_mux_write(uint64_t job, uint64_t flags, uint64_t *status);
#endif
