/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_INPUT_STREAMS_H
#define VIVE_FFMPEG_INPUT_STREAMS_H
#include <stdbool.h>
#include <stdint.h>
bool ffib_audio(uint64_t);
bool ffib_canvas(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffib_connect(uint64_t, uint64_t *);
bool ffib_crop(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffib_decoder(uint64_t, uint64_t *);
bool ffib_dvb(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffib_enable(uint64_t, uint64_t);
bool ffib_error(uint64_t, uint64_t, uint64_t);
bool ffib_fallback(uint64_t, uint64_t *);
bool ffib_filter_add(uint64_t, uint64_t *);
bool ffib_filter_options(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffib_filter_use(uint64_t, uint64_t, uint64_t *);
bool ffib_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffib_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ffib_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffib_node(uint64_t, uint64_t);
bool ffib_register(uint64_t, uint64_t *);
bool ffib_save_canvas(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ffib_save_crop(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffib_set_dvb(uint64_t, uint64_t);
bool ffib_set_flags(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ffib_set_rate(uint64_t, uint64_t);
bool ffib_trim(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ffib_type(uint64_t, uint64_t *);
bool ffib_video_rate(uint64_t, uint64_t *);
bool ffib_view(uint64_t, uint64_t *);
bool ffib_wall(uint64_t, uint64_t *, uint64_t *);
bool vive_ffmpeg_stream_filter(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_ffmpeg_use_stream(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
