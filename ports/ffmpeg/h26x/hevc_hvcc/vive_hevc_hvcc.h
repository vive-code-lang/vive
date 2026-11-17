/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_HVCC_H
#define VIVE_HEVC_HVCC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_extra_shape(const uint8_t *data, size_t size, uint64_t *mode, uint64_t *width, uint64_t *arrays);
bool vive_hevc_read_configuration(const uint8_t *data, size_t size, uint64_t job,
                                  uint64_t strict, uint64_t *status);
bool vive_hevc_apply_configuration(uint64_t job, uint64_t first, uint64_t *status);
bool ff_vive_hvcc_current_width(uint64_t job, uint64_t *width);
bool ff_vive_hvcc_bad_array(uint64_t, uint64_t, uint64_t);
bool ff_vive_hvcc_bad_length(uint64_t, uint64_t *);
bool ff_vive_hvcc_context_read(uint64_t, uint64_t *);
bool ff_vive_hvcc_context_sei(uint64_t, uint64_t *);
bool ff_vive_hvcc_context_sequence(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hvcc_context_slots(uint64_t, uint64_t *);
bool ff_vive_hvcc_context_stream(uint64_t, uint64_t);
bool ff_vive_hvcc_context_views(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hvcc_ignore(uint64_t, uint64_t);
bool ff_vive_hvcc_mode(uint64_t, uint64_t);
bool ff_vive_hvcc_pps(uint64_t, uint64_t *);
bool ff_vive_hvcc_sei(uint64_t, uint64_t *);
bool ff_vive_hvcc_select(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hvcc_split(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hvcc_sps(uint64_t, uint64_t *);
bool ff_vive_hvcc_uninit(uint64_t);
bool ff_vive_hvcc_vps(uint64_t, uint64_t *);
bool ff_vive_hvcc_width(uint64_t, uint64_t);
#endif
