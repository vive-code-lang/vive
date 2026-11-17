/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MOVIE_BUFFERS_API_H
#define VIVE_MOVIE_BUFFERS_API_H
#include <stdbool.h>
#include <stdint.h>

bool vmb_layout_differs(uint64_t, uint64_t *);
bool vmb_codec_buffer(uint64_t, uint64_t *);
bool vmb_align_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vmb_video_buffer(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vmb_audio_buffer(uint64_t, uint64_t, uint64_t *);
bool vmb_copy_properties(uint64_t, uint64_t);
bool vmb_unref_frame(uint64_t);
bool vmb_move_to_decoder(uint64_t, uint64_t);
bool vmb_free_buffer(uint64_t);
bool vmb_restore_dimensions(uint64_t, uint64_t, uint64_t);
bool vmb_stream_kind(uint64_t, uint64_t, uint64_t *);
bool vmb_format(uint64_t, uint64_t, uint64_t *);
bool vmb_color_space(uint64_t, uint64_t, uint64_t *);
bool vmb_color_range(uint64_t, uint64_t, uint64_t *);
bool vmb_sample_rate(uint64_t, uint64_t, uint64_t *);
bool vmb_channel_layout(uint64_t, uint64_t, uint64_t *);
bool vmb_time_base(uint64_t);
bool vmb_video_props(uint64_t);
bool vmb_bind_link(uint64_t);

bool vive_movie_get_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_movie_query_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_movie_output_props(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
