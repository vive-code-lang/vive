/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_VPS_H
#define VIVE_HEVC_VPS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vps_log_profile(uint64_t context, uint64_t profile);
bool ff_vive_vps_create(uint64_t job, uint64_t *ok);
bool ff_vive_vps_capture(uint64_t job, uint64_t id, uint64_t *ok);
bool ff_vive_vps_discard(uint64_t job);
bool ff_vive_vps_replace(uint64_t job, uint64_t id);
bool ff_vive_vps_notice(uint64_t job, uint64_t code, uint64_t value);
bool ff_vive_vps_limits(uint64_t job, uint64_t layers, uint64_t sublayers, uint64_t nested);
bool ff_vive_vps_ptl(uint64_t job, uint64_t layers, uint64_t pos, uint64_t *next, uint64_t *ok);
bool ff_vive_vps_ordering(uint64_t job, uint64_t all);
bool ff_vive_vps_buffer_limit(uint64_t job, uint64_t index, uint64_t buffer, uint64_t reorder, uint64_t latency);
bool ff_vive_vps_layer_sets(uint64_t job, uint64_t maximum, uint64_t sets,
                            uint64_t outputs, uint64_t mask);
bool ff_vive_vps_timing(uint64_t job, uint64_t present, uint64_t units, uint64_t scale,
                        uint64_t proportional, uint64_t ticks, uint64_t count);
bool ff_vive_vps_allocate_hrd(uint64_t job, uint64_t count, uint64_t *ok);
bool ff_vive_vps_hrd(uint64_t job, uint64_t index, uint64_t common, uint64_t layers,
                       uint64_t pos, uint64_t *next);
bool ff_vive_vps_layer_info(uint64_t job, uint64_t count, uint64_t base, uint64_t others);
bool ff_vive_vps_layer_count(uint64_t job, uint64_t count);
bool ff_vive_vps_extension(uint64_t job, uint64_t mask, uint64_t pos, uint64_t *next, uint64_t *status);
bool ff_vive_vps_cached(uint64_t job, uint64_t id, const uint8_t *src, size_t size,
                        uint64_t *existing, uint64_t *same);

bool vive_hevc_ptl(const uint8_t *src, size_t size, uint64_t pos, uint64_t end, uint64_t limit,
                   uint64_t context, uint64_t present, uint64_t layers,
                   uint8_t *profiles, size_t profiles_size, uint8_t *profile_flags, size_t profile_size,
                   uint8_t *level_flags, size_t level_size, uint64_t *next, uint64_t *error, uint64_t *detail);
bool vive_hevc_hrd(const uint8_t *src, size_t size, uint64_t pos, uint64_t limit,
                   uint64_t common, uint64_t layers, uint64_t big,
                   uint8_t *hdr, size_t hdr_size, uint8_t *counts, size_t counts_size,
                   uint8_t *duration, size_t duration_size, uint8_t *nal, size_t nal_size,
                   uint8_t *vcl, size_t vcl_size, uint64_t *next, uint64_t *error, uint64_t *detail);
bool vive_hevc_decode_vps(const uint8_t *src, size_t size, uint64_t pos, uint64_t end, uint64_t limit,
                          uint64_t job, uint64_t explode, uint64_t *next, uint64_t *result);
bool vive_hevc_vps_equal(const uint8_t *src, size_t size, const uint8_t *old, size_t old_size, uint64_t *same);
#endif
