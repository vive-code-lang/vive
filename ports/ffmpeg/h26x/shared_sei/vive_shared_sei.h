/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SHARED_SEI_H
#define VIVE_FFMPEG_SHARED_SEI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "userdata_abi.h"
#include "frame_abi.h"

bool vive_h2645_sei_dispatch(const uint8_t *, size_t, uint64_t job, uint64_t type,
                            uint64_t h264, uint64_t hevc, uint64_t *status);
bool ff_vive_csei_bits(uint64_t job, uint64_t width, uint64_t *value);
bool ff_vive_csei_skip(uint64_t job, uint64_t width);
bool ff_vive_csei_ue(uint64_t job, uint64_t *value);
bool ff_vive_csei_se(uint64_t job, uint64_t *value);
bool ff_vive_csei_advance(uint64_t job, uint64_t count);
bool ff_vive_csei_orientation(uint64_t job, uint64_t present);
bool ff_vive_csei_flip(uint64_t job, uint64_t h, uint64_t v, uint64_t angle);
bool ff_vive_csei_pack_begin(uint64_t job, uint64_t id, uint64_t cancel, uint64_t present);
bool ff_vive_csei_pack_fields(uint64_t job, uint64_t arrangement, uint64_t sampling, uint64_t interpretation, uint64_t frame0);
bool ff_vive_csei_pack_period(uint64_t job, uint64_t period);
bool ff_vive_csei_transfer(uint64_t job, uint64_t value);
bool ff_vive_csei_light(uint64_t job, uint64_t max_light, uint64_t avg_light);
bool ff_vive_csei_primary(uint64_t job, uint64_t i, uint64_t x, uint64_t y);
bool ff_vive_csei_mastering(uint64_t job, uint64_t wx, uint64_t wy, uint64_t maximum, uint64_t minimum);
bool ff_vive_csei_illumination(uint64_t job, uint64_t value);
bool ff_vive_csei_ambient_x(uint64_t job, uint64_t value);
bool ff_vive_csei_ambient_y(uint64_t job, uint64_t value);
bool ff_vive_csei_ambient_present(uint64_t job);
bool ff_vive_csei_drop_grain(uint64_t job);
bool ff_vive_csei_new_grain(uint64_t job, uint64_t *status);
bool ff_vive_csei_grain_model(uint64_t job, uint64_t model, uint64_t separate);
bool ff_vive_csei_grain_colour(uint64_t job, uint64_t luma, uint64_t chroma, uint64_t full, uint64_t primaries, uint64_t trc, uint64_t matrix);
bool ff_vive_csei_grain_blend(uint64_t job, uint64_t blend, uint64_t scale);
bool ff_vive_csei_grain_component(uint64_t job, uint64_t c, uint64_t present);
bool ff_vive_csei_grain_counts(uint64_t job, uint64_t c, uint64_t intervals, uint64_t values);
bool ff_vive_csei_grain_interval(uint64_t job, uint64_t c, uint64_t i, uint64_t low, uint64_t high);
bool ff_vive_csei_grain_value(uint64_t job, uint64_t c, uint64_t i, uint64_t j, uint64_t value);
bool ff_vive_csei_grain_period(uint64_t job, uint64_t period);
bool ff_vive_csei_grain_persistence(uint64_t job, uint64_t flag);
bool ff_vive_csei_grain_present(uint64_t job);

bool vive_sei_replace(uint64_t job, uint64_t *status);
bool vive_sei_reset(uint64_t job);
bool vive_sei_side_data(uint64_t job, uint64_t *status);
bool ff_vive_csei_dest_count(uint64_t job, uint64_t *destination);
bool ff_vive_csei_source_counts(uint64_t job, uint64_t *source, uint64_t *grain_sets);
bool ff_vive_csei_replace_cc(uint64_t job, uint64_t *error);
bool ff_vive_csei_replace_lcevc(uint64_t job, uint64_t *error);
bool ff_vive_csei_reserve_refs(uint64_t job, uint64_t count, uint64_t *error);
bool ff_vive_csei_retain_ref(uint64_t job, uint64_t index, uint64_t *error);
bool ff_vive_csei_replace_set(uint64_t job, uint64_t i, uint64_t *error);
bool ff_vive_csei_copy_metadata(uint64_t job);
bool ff_vive_csei_replace_grain(uint64_t job);
bool ff_vive_csei_clear_count(uint64_t job);
bool ff_vive_csei_unref_user(uint64_t job, uint64_t i);
bool ff_vive_csei_clear_allocation(uint64_t job);
bool ff_vive_csei_clear_cc(uint64_t job);
bool ff_vive_csei_clear_hdr_plus(uint64_t job);
bool ff_vive_csei_clear_hdr_vivid(uint64_t job);
bool ff_vive_csei_clear_lcevc(uint64_t job);
bool ff_vive_csei_clear_presence(uint64_t job);
bool ff_vive_csei_clear_grain(uint64_t job);
bool ff_vive_csei_clear_grain_sets(uint64_t job);
bool ff_vive_csei_out_users(uint64_t job, uint64_t *count);
bool ff_vive_csei_out_has_user(uint64_t job, uint64_t i, uint64_t *present);
bool ff_vive_csei_out_add_user(uint64_t job, uint64_t i, uint64_t *attached);
bool ff_vive_csei_out_drop_user(uint64_t job, uint64_t i);
bool ff_vive_csei_out_reset_users(uint64_t job);
bool ff_vive_csei_out_flags(uint64_t job, uint64_t *ambient, uint64_t *mastering, uint64_t *light, uint64_t *strict);
bool ff_vive_csei_out_alloc_env(uint64_t job, uint64_t *status);
bool ff_vive_csei_out_wrap_env(uint64_t job, uint64_t *status);
bool ff_vive_csei_out_free_env(uint64_t job);
bool ff_vive_csei_out_attach_env(uint64_t job, uint64_t *status);
bool ff_vive_csei_out_fill_env(uint64_t job, uint64_t lux_den, uint64_t xy_den);
bool ff_vive_csei_out_new_mastering(uint64_t job, uint64_t *status, uint64_t *writable);
bool ff_vive_csei_out_read_primary(uint64_t job, uint64_t i, uint64_t *x, uint64_t *y);
bool ff_vive_csei_out_write_primary(uint64_t job, uint64_t i, uint64_t x, uint64_t y, uint64_t denominator);
bool ff_vive_csei_out_display_bounds(uint64_t job, uint64_t *wx, uint64_t *wy, uint64_t *low, uint64_t *high);
bool ff_vive_csei_out_write_bounds(uint64_t job, uint64_t wx, uint64_t wy, uint64_t minimum, uint64_t maximum, uint64_t chroma_den, uint64_t luma_den);
bool ff_vive_csei_out_display_valid(uint64_t job, uint64_t primaries, uint64_t luminance);
bool ff_vive_csei_out_new_light(uint64_t job, uint64_t *status, uint64_t *writable);
bool ff_vive_csei_out_emit_light(uint64_t job);
#endif
