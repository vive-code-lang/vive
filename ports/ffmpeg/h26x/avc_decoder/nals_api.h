/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_NALS_API_H
#define VIVE_FFMPEG_AVC_NALS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vnd_begin(uint64_t);
bool vnd_clear_slices(uint64_t);
bool vnd_clear_picture(uint64_t);
bool vnd_split(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vnd_count(uint64_t, uint64_t *);
bool vnd_nal(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_prefix(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_intra_only(uint64_t, uint64_t);
bool vnd_needed(uint64_t, uint64_t *);
bool vnd_explode(uint64_t, uint64_t *);
bool vnd_threaded(uint64_t, uint64_t *);
bool vnd_skip(uint64_t, uint64_t *);
bool vnd_current(uint64_t, uint64_t, uint64_t);
bool vnd_leading_byte(uint64_t, uint64_t *);
bool vnd_invalid_idr(uint64_t);
bool vnd_idr(uint64_t);
bool vnd_recovery(uint64_t);
bool vnd_has_slice(uint64_t);
bool vnd_queue(uint64_t, uint64_t, uint64_t *);
bool vnd_clear_queued_refs(uint64_t);
bool vnd_slice_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_finish_setup(uint64_t);
bool vnd_hardware(uint64_t, uint64_t *);
bool vnd_start_frame(uint64_t, uint64_t, uint64_t *);
bool vnd_queue_depth(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_hw_slice(uint64_t, uint64_t, uint64_t *);
bool vnd_execute(uint64_t, uint64_t *);
bool vnd_setup_done(uint64_t, uint64_t *);
bool vnd_sei(uint64_t, uint64_t, uint64_t *);
bool vnd_sei_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_green(uint64_t);
bool vnd_hw_params_available(uint64_t, uint64_t *);
bool vnd_hw_params(uint64_t, uint64_t, uint64_t *);
bool vnd_sps_copy(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vnd_sps_tolerant(uint64_t, uint64_t);
bool vnd_pps(uint64_t, uint64_t, uint64_t *);
bool vnd_report(uint64_t, uint64_t, uint64_t);
bool vnd_decode_state(uint64_t, uint64_t *, uint64_t *);
bool vnd_add_flags(uint64_t, uint64_t);
bool vnd_er_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_er_refs(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_er_current(uint64_t);
bool vnd_er_last(uint64_t, uint64_t);
bool vnd_er_next(uint64_t);
bool vnd_er_frame_end(uint64_t, uint64_t *);
bool vnd_er_clear_last(uint64_t);
bool vnd_progress_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vnd_progress(uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_nal_prefix(const uint8_t *data, size_t bytes, uint64_t limit,
                         uint64_t *first_mb, uint64_t *slice_type);
bool vive_avc_nal_last_needed(uint64_t decoder, uint64_t count, uint64_t *result);
bool vive_avc_decode_nals(const uint8_t *data, size_t bytes, uint64_t decoder, uint64_t packet,
                          uint64_t chunks, uint64_t first_field, uint64_t length_size,
                          uint64_t avc, uint64_t *result);
#endif
#endif
