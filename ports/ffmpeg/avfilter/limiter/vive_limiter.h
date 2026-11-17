/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LIMITER_H
#define VIVE_FFMPEG_LIMITER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vli_allocate(uint64_t, uint64_t);
bool vli_audio(uint64_t, uint64_t, uint64_t);
bool vli_crop(uint64_t, uint64_t, uint64_t);
bool vli_dequeue(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vli_enqueue(uint64_t, uint64_t, uint64_t);
bool vli_filter_pad(uint64_t, uint64_t, uint64_t *);
bool vli_free_fifo(uint64_t);
bool vli_free_ring(uint64_t);
bool vli_geometry(uint64_t, uint64_t *, uint64_t *);
bool vli_output(uint64_t, uint64_t, uint64_t *);
bool vli_properties(uint64_t, uint64_t);
bool vli_pull(uint64_t, uint64_t *);
bool vli_release(uint64_t);
bool vli_silence(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vli_small_attack(uint64_t);
bool vli_stamp(uint64_t, uint64_t);
bool vli_submit(uint64_t, uint64_t, uint64_t *);

bool vive_limiter_audio(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                        uint8_t *ring, size_t ring_size, uint8_t *events, size_t events_size,
                        uint8_t *engine, size_t engine_size, uint64_t channels, uint64_t rate,
                        uint64_t release, uint64_t limit, uint64_t input_gain, uint64_t output_gain,
                        uint64_t asc, uint64_t adaptive, uint64_t auto_level, uint64_t big);
bool vive_limiter_init(uint8_t *engine, size_t engine_size, uint64_t attack, uint64_t release,
                       uint64_t asc, uint64_t *attack_seconds, uint64_t *release_seconds, uint64_t *coefficient);
bool vive_limiter_config(uint64_t ctx, uint8_t *timing, size_t timing_size, uint64_t rate,
                         uint64_t channels, uint64_t attack, uint64_t latency, uint64_t missing_pts,
                         uint64_t no_memory, uint64_t invalid, uint64_t *status);
bool vive_limiter_frame(uint64_t ctx, uint8_t *timing, size_t timing_size, uint64_t input,
                        uint64_t writable, uint64_t samples, uint64_t pts, uint64_t time_num,
                        uint64_t time_den, uint64_t missing_pts, uint64_t no_memory, uint64_t *status);
bool vive_limiter_crop(uint8_t *samples, size_t size, uint64_t skip, uint64_t count, uint64_t channels);
bool vive_limiter_request(uint64_t ctx, uint8_t *timing, size_t timing_size,
                          uint64_t eof, uint64_t no_memory, uint64_t *status);
bool vive_limiter_uninit(uint64_t ctx);
#endif
