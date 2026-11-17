/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MUX_WRITER_H
#define VIVE_VVC_MUX_WRITER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mux_vvc_write(uint8_t *packed, size_t capacity, uint64_t job, uint64_t *status);
bool ff_vive_vvcw_set_rates(uint64_t job, uint64_t average, uint64_t constant);
bool ff_vive_vvcw_picture(uint64_t job, uint64_t *length_size, uint64_t *present, uint64_t *ols,
                          uint64_t *layers, uint64_t *chroma, uint64_t *depth, uint64_t *width,
                          uint64_t *height, uint64_t *arrays);
bool ff_vive_vvcw_ptl(uint64_t job, uint64_t *count, uint64_t *profile, uint64_t *tier, uint64_t
                      *level, uint64_t *frame, uint64_t *multi, uint64_t *profiles);
bool ff_vive_vvcw_constraint(uint64_t job, uint64_t i, uint64_t *value);
bool ff_vive_vvcw_sublayer(uint64_t job, uint64_t i, uint64_t *present, uint64_t *level);
bool ff_vive_vvcw_subprofile(uint64_t job, uint64_t i, uint64_t *profile);
bool ff_vive_vvcw_array(uint64_t job, uint64_t i, uint64_t *count, uint64_t *type, uint64_t
                        *complete);
bool ff_vive_vvcw_length(uint64_t job, uint64_t i, uint64_t j, uint64_t *size);
bool ff_vive_vvcw_trace(uint64_t tag, uint64_t value);
bool ff_vive_vvcw_trace_at(uint64_t tag, uint64_t i, uint64_t value);
bool ff_vive_vvcw_trace_length(uint64_t i, uint64_t j, uint64_t value);
bool ff_vive_vvcw_u8(uint64_t job, uint64_t value);
bool ff_vive_vvcw_be16(uint64_t job, uint64_t value);
bool ff_vive_vvcw_be32(uint64_t job, uint64_t value);
bool ff_vive_vvcw_packed(uint64_t job, uint64_t size);
bool ff_vive_vvcw_unit(uint64_t job, uint64_t i, uint64_t j, uint64_t size);
bool ff_vive_vvcw_missing(uint64_t job);
bool ff_vive_vvcw_invalid(uint64_t *error);
#endif
