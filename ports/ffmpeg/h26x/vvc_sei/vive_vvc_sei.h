/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_SEI_H
#define VIVE_VVC_SEI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vvc_sei_decode(uint64_t job, uint64_t present, uint64_t count, uint64_t invalid, uint64_t nomem, uint64_t *status);
bool vive_vvc_sei_replace(uint64_t job, uint64_t *status);
bool vive_vvc_sei_reset(uint64_t job);

bool ff_vive_vsei_select(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsei_release_grain(uint64_t);
bool ff_vive_vsei_allocate_grain(uint64_t, uint64_t *);
bool ff_vive_vsei_grain_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_grain_present(uint64_t, uint64_t);
bool ff_vive_vsei_grain_model(uint64_t);
bool ff_vive_vsei_explicit_colour(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_sequence_colour(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_grain_depths(uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_grain_scaling(uint64_t);
bool ff_vive_vsei_grain_component(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsei_grain_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_grain_counts(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_grain_interval(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_grain_persistence(uint64_t);
bool ff_vive_vsei_hash_header(uint64_t, uint64_t *);
bool ff_vive_vsei_hash_md5(uint64_t);
bool ff_vive_vsei_hash_crc(uint64_t);
bool ff_vive_vsei_hash_sum(uint64_t);
bool ff_vive_vsei_orientation(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_orientation_present(uint64_t, uint64_t);
bool ff_vive_vsei_orientation_values(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_light(uint64_t);
bool ff_vive_vsei_field(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vsei_mark_field(uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_field_parity(uint64_t, uint64_t);
bool ff_vive_vsei_field_periods(uint64_t, uint64_t);
bool ff_vive_vsei_ambient(uint64_t);
bool ff_vive_vsei_mastering_primary(uint64_t, uint64_t);
bool ff_vive_vsei_mastering_limits(uint64_t);
bool ff_vive_vsei_registered_bytes(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vsei_unregistered_bytes(uint64_t, uint64_t *);
bool ff_vive_vsei_shared_user_data(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vsei_log_sps(uint64_t);
bool ff_vive_vsei_log_skipped(uint64_t, uint64_t);
bool ff_vive_vsei_log_invalid(uint64_t, uint64_t, uint64_t);
bool ff_vive_vsei_clear(uint64_t);
bool ff_vive_vsei_replace_common(uint64_t, uint64_t *);
bool ff_vive_vsei_reset_common(uint64_t);
#endif
