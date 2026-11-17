/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_BIQUADS_H
#define VIVE_FFMPEG_BIQUADS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "config_io.h"

bool vbi_output_status(uint64_t, uint64_t *);
bool vbi_stop_input(uint64_t, uint64_t);
bool vbi_take_input(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbi_queued(uint64_t, uint64_t *);
bool vbi_input_status(uint64_t, uint64_t *, uint64_t *);
bool vbi_drain_input(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbi_publish_status(uint64_t, uint64_t, uint64_t);
bool vbi_output_wanted(uint64_t);
bool vbi_request_input(uint64_t);
bool vbi_ensure_frame(uint64_t, uint64_t, uint64_t);
bool vbi_ensure_clips(uint64_t);
bool vbi_silence(uint64_t, uint64_t);
bool vbi_drop_slot(uint64_t, uint64_t);
bool vbi_drop_clips(uint64_t);
bool vbi_drop_layout(uint64_t);
bool vbi_copy_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vbi_pad_plane(uint64_t, uint64_t, uint64_t);
bool vbi_slide_plane(uint64_t, uint64_t);
bool vbi_copy_cache(uint64_t);
bool vbi_clear_cache(uint64_t);
bool vbi_reverse_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vbi_filter_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vbi_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vbi_apply_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vbi_configure(uint64_t, uint64_t *);
bool vbi_bypass(uint64_t, uint64_t *);
bool vbi_layout(uint64_t, uint64_t *);
bool vbi_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbi_output_new(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbi_release(uint64_t);
bool vbi_forward(uint64_t, uint64_t, uint64_t *);
bool vbi_channels(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vbi_timestamp(uint64_t, uint64_t, uint64_t);
bool vbi_ready(uint64_t);

typedef bool ViveBiquadRow(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
ViveBiquadRow vive_biquad_row_s16, vive_biquad_row_s32, vive_biquad_row_f32, vive_biquad_row_f64;
bool vive_biquad_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_biquad_uninit(uint64_t);
bool vive_biquad_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_biquad_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_biquad_plane_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_biquad_plane_zero(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_biquad_plane_slide(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_biquad_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_biquad_reverse(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
