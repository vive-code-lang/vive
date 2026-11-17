/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_SEI_H
#define VIVE_FFMPEG_HEVC_SEI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_sei_decode(const uint8_t *, size_t, uint64_t job, uint64_t nal, uint64_t *);
bool vive_hevc_sei_header(const uint8_t *, size_t, uint64_t offset,
                         uint64_t *type, uint64_t *begin, uint64_t *size);
bool ff_vive_hsei_begin(uint64_t, uint64_t, uint64_t);
bool ff_vive_hsei_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hsei_wide(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hsei_ue(uint64_t, uint64_t *);
bool ff_vive_hsei_ue_long(uint64_t, uint64_t *);
bool ff_vive_hsei_se(uint64_t, uint64_t *);
bool ff_vive_hsei_sps(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_hsei_hash(uint64_t, uint64_t, uint64_t);
bool ff_vive_hsei_common(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hsei_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_hsei_picture(uint64_t, uint64_t);
bool ff_vive_hsei_active(uint64_t, uint64_t);
bool ff_vive_hsei_recovery(uint64_t, uint64_t, uint64_t, uint64_t);

#define HSEI_CLOCK_VALUES(X) X(num_clock_ts)
#define HSEI_DISPLAY_VALUES(X) \
    X(prec_ref_display_width) X(ref_viewing_distance_flag) X(prec_ref_viewing_dist) \
    X(num_ref_displays) X(three_dimensional_reference_displays_extension_flag)
#define HSEI_CLOCK_SLOTS(X) \
    X(clock_timestamp_flag) X(units_field_based_flag) X(counting_type) X(full_timestamp_flag) \
    X(discontinuity_flag) X(cnt_dropped_flag) X(n_frames) X(seconds_flag) X(minutes_flag) \
    X(hours_flag) X(seconds_value) X(minutes_value) X(hours_value) X(time_offset_length) X(time_offset_value)
#define HSEI_DISPLAY_SLOTS(X) \
    X(left_view_id) X(right_view_id) X(exponent_ref_display_width) X(exponent_ref_viewing_distance) \
    X(mantissa_ref_display_width) X(mantissa_ref_viewing_distance) X(additional_shift_present_flag) X(num_sample_shift)
#define HSEI_VALUE(name) bool ff_vive_hsei_##name(uint64_t, uint64_t);
#define HSEI_SLOT(name) bool ff_vive_hsei_##name(uint64_t, uint64_t, uint64_t);
HSEI_CLOCK_VALUES(HSEI_VALUE)
HSEI_DISPLAY_VALUES(HSEI_VALUE)
HSEI_CLOCK_SLOTS(HSEI_SLOT)
HSEI_DISPLAY_SLOTS(HSEI_SLOT)
HSEI_VALUE(timecode_present)
HSEI_VALUE(display_present)
#undef HSEI_VALUE
#undef HSEI_SLOT
#endif
