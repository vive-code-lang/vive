/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_APHASEMETER_H
#define VIVE_FFMPEG_APHASEMETER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_phase_prepare(uint8_t *pic, size_t pic_size, uint64_t stride, uint64_t width, uint64_t height,
                        uint64_t fresh);
bool vive_phase_measure(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size, uint64_t stride,
                        uint64_t width, uint64_t height, uint64_t video, uint64_t median, uint64_t color,
                        uint64_t contrast, uint64_t big, uint64_t *averaged);
bool vive_phase_init(uint64_t ctx, uint64_t video, uint64_t *code);
bool vive_phase_formats(uint64_t job, uint64_t video, uint64_t *code);
bool vive_phase_input(uint64_t ctx, uint64_t microseconds, uint64_t rate, uint64_t numerator,
                      uint64_t denominator, uint64_t video);
bool vive_phase_output(uint64_t ctx, uint8_t *state, size_t state_size, const uint8_t *name,
                       size_t name_size, uint64_t invalid, uint64_t *code);
bool vive_phase_activate(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t video, uint64_t phasing,
                         uint64_t hop, uint64_t duration, uint64_t tolerance, uint64_t angle, uint64_t oom,
                         uint64_t not_ready, uint64_t *code);
bool vive_phase_uninit(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t phasing, uint64_t duration);

bool vph_add_pad(uint64_t, uint64_t, uint64_t *);
bool vph_allocate(uint64_t);
bool vph_audio_formats(uint64_t, uint64_t *);
bool vph_backward(uint64_t, uint64_t, uint64_t *);
bool vph_clock(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vph_clone(uint64_t, uint64_t, uint64_t *);
bool vph_configure_input(uint64_t, uint64_t, uint64_t);
bool vph_consume_count(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vph_consume_frame(uint64_t, uint64_t *, uint64_t *);
bool vph_dispose(uint64_t);
bool vph_end(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vph_finished(uint64_t, uint64_t, uint64_t *);
bool vph_fits(uint64_t, uint64_t *);
bool vph_measure(uint64_t, uint64_t, uint64_t *);
bool vph_median_state(uint64_t, uint64_t);
bool vph_parse_color(uint64_t, uint64_t *);
bool vph_prepare(uint64_t, uint64_t);
bool vph_release(uint64_t);
bool vph_request(uint64_t);
bool vph_start(uint64_t, uint64_t, uint64_t, uint64_t);
bool vph_stereo(uint64_t, uint64_t *);
bool vph_stop(uint64_t, uint64_t);
bool vph_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vph_tag(uint64_t, uint64_t);
bool vph_video_formats(uint64_t, uint64_t *);
bool vph_video_link(uint64_t);
bool vph_video_pts(uint64_t, uint64_t, uint64_t *);
bool vph_wanted(uint64_t, uint64_t, uint64_t *);
bool vph_writable(uint64_t, uint64_t *);
#endif
