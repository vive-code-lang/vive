/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AUDIO_FRAMES_H
#define VIVE_FFMPEG_AUDIO_FRAMES_H
#include <stdbool.h>
#include <stdint.h>

int ff_vive_audio_result(bool accepted, const uint64_t *status);

bool vaf_out_status(uint64_t, uint64_t *);
bool vaf_stop_input(uint64_t, uint64_t);
bool vaf_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vaf_set_status(uint64_t, uint64_t, uint64_t);
bool vaf_wanted(uint64_t, uint64_t *);
bool vaf_request(uint64_t);
bool vaf_take(uint64_t, uint64_t *, uint64_t *);
bool vaf_take_samples(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vaf_buffer(uint64_t, uint64_t, uint64_t *);
bool vaf_samples(uint64_t, uint64_t *, uint64_t *);
bool vaf_silence(uint64_t, uint64_t, uint64_t);
bool vaf_send(uint64_t, uint64_t, uint64_t *);
bool vaf_free(uint64_t);
bool vaf_queued_samples(uint64_t, uint64_t *);
bool vaf_queued_frames(uint64_t, uint64_t *);
bool vaf_ready(uint64_t);
bool vaf_copy_props(uint64_t, uint64_t, uint64_t *);
bool vaf_copy_data(uint64_t, uint64_t, uint64_t *);
bool vaf_copy_prefix(uint64_t, uint64_t, uint64_t);
bool vaf_clock(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vaf_pts(uint64_t, uint64_t);
bool vaf_size_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vaf_all_rates(uint64_t, uint64_t *);
bool vaf_one_rate(uint64_t, uint64_t, uint64_t *);
bool vaf_rate_stamp(uint64_t, uint64_t, uint64_t);
bool vaf_pad_eof(uint64_t);
bool vaf_whole_left(uint64_t, uint64_t, uint64_t);
bool vaf_pad_start(uint64_t, uint64_t);
bool vaf_pad_left(uint64_t, uint64_t, uint64_t);
bool vaf_next_pts(uint64_t, uint64_t);

bool vaf_end_formats(uint64_t, uint64_t);
bool vaf_end_rates(uint64_t, uint64_t);
bool vaf_end_layouts(uint64_t, uint64_t);
bool vaf_select_formats(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vaf_select_rates(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vaf_select_layouts(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_format_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_format_query(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_copy_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_size_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_rate_formats(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_rate_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_af_rate_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_af_pad_init(uint64_t, uint64_t, uint64_t *);
bool vive_af_pad_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_af_pad_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
