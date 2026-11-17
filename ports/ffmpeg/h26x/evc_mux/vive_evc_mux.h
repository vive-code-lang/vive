/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_MUX_H
#define VIVE_EVC_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_evc_mux_group(uint64_t kind, uint64_t *group);
bool vive_evc_mux_record(const uint8_t *src, size_t size, uint8_t *header, size_t capacity,
                         uint64_t job, uint64_t length, uint64_t complete, uint64_t reader_max,
                         uint64_t unchecked, uint64_t *status);
bool ff_vive_evcmux_grow(uint64_t job, uint64_t group, uint64_t lengths, uint64_t count, uint64_t *status);
bool ff_vive_evcmux_store(uint64_t job, uint64_t group, uint64_t index, uint64_t offset, uint64_t length);
bool ff_vive_evcmux_release(uint64_t job, uint64_t group);
bool ff_vive_evcmux_size(uint64_t job, uint64_t group, uint64_t index, uint64_t *length);
bool ff_vive_evcmux_trace(uint64_t job, uint64_t field, uint64_t group, uint64_t index, uint64_t value);
bool ff_vive_evcmux_source(uint64_t job, uint64_t length);
bool ff_vive_evcmux_field(uint64_t job, uint64_t width, uint64_t value);
bool ff_vive_evcmux_nal(uint64_t job, uint64_t group, uint64_t index);
#endif
