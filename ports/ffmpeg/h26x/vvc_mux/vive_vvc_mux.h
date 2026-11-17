/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MUX_H
#define VIVE_VVC_MUX_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include "vive_vvc_mux_parameters.h"
#include "vive_vvc_mux_writer.h"

bool ff_vive_vmux_open_unit(uint64_t job, uint64_t at, uint64_t n, uint64_t *status, uint64_t *type);
bool ff_vive_vmux_free_unit(uint64_t job);
bool ff_vive_vmux_count(uint64_t job, uint64_t group, uint64_t *n);
bool ff_vive_vmux_pointers(uint64_t job, uint64_t group, uint64_t n, uint64_t *status);
bool ff_vive_vmux_lengths(uint64_t job, uint64_t group, uint64_t n, uint64_t *status);
bool ff_vive_vmux_store(uint64_t job, uint64_t group, uint64_t index, uint64_t at, uint64_t n, uint64_t type);
bool ff_vive_vmux_set_complete(uint64_t job, uint64_t group, uint64_t complete);
bool ff_vive_vmux_count_array(uint64_t job);
bool ff_vive_vmux_vps(uint64_t job, uint64_t *status);
bool ff_vive_vmux_sps(uint64_t job, uint64_t *status);
bool ff_vive_vmux_pps(uint64_t job, uint64_t *status);
bool ff_vive_vmux_init(uint64_t job, uint64_t length, uint64_t frame_only, uint64_t multilayer);
bool ff_vive_vmux_release_array(uint64_t job, uint64_t group);
bool ff_vive_vmux_clear_count(uint64_t job);
bool ff_vive_vmux_write(uint64_t job, uint64_t *status);
bool ff_vive_vmux_copy(uint64_t job);
bool ff_vive_vmux_invalid(uint64_t *status);
bool ff_vive_vmux_normalize(uint64_t job, uint64_t *status);
bool ff_vive_vmux_visit(uint64_t job, uint64_t complete, uint64_t collect, uint64_t *status, uint64_t *count);
bool ff_vive_vmux_release_input(uint64_t job);
bool ff_vive_vmux_passthrough(uint64_t job, uint64_t *status);
bool ff_vive_vmux_write_unit(uint64_t job, uint64_t at, uint64_t n);
bool ff_vive_vmux_dyn_open(uint64_t job, uint64_t *status);
bool ff_vive_vmux_package(uint64_t job, uint64_t filter, uint64_t *status);
bool ff_vive_vmux_dyn_abort(uint64_t job);
bool ff_vive_vmux_dyn_close(uint64_t job);
bool vive_vvc_mux_group(uint64_t type, uint64_t *group);
bool vive_vvc_mux_units(const uint8_t *src, size_t length, uint64_t job, uint64_t complete, uint64_t collect, uint64_t *status, uint64_t *removed);
bool vive_vvc_mux_configuration(const uint8_t *src, size_t length, uint64_t job, uint64_t complete, uint64_t *status);
bool vive_vvc_mux_sample(uint64_t job, uint64_t filter, uint64_t *status, uint64_t *removed);
bool vive_vvc_mux_sample_buffer(uint64_t job, uint64_t filter, uint64_t *status);
#endif
