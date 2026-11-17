/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAV_PEAK_ABI_H
#define VIVE_WAV_PEAK_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wav_peak_accumulate(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_wav_peak_chunk(uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_wav_peak_deinit(uint64_t);
bool vive_wav_peak_emit(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_peak_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_peak_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_peak_packet(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_wp_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wp_begin(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_wp_blob(uint64_t, const uint8_t *, size_t);
bool ff_vive_wp_block_size(uint64_t, uint64_t *);
bool ff_vive_wp_channel_count(uint64_t, uint64_t *);
bool ff_vive_wp_clock(uint64_t *);
bool ff_vive_wp_data(uint64_t, uint64_t *);
bool ff_vive_wp_disable(uint64_t);
bool ff_vive_wp_end(uint64_t, uint64_t);
bool ff_vive_wp_envelope(uint64_t, uint64_t);
bool ff_vive_wp_finish(uint64_t, uint64_t *);
bool ff_vive_wp_flags(uint64_t, uint64_t *);
bool ff_vive_wp_frame_count(uint64_t, uint64_t *);
bool ff_vive_wp_increment(uint64_t, uint64_t);
bool ff_vive_wp_log(uint64_t, uint64_t);
bool ff_vive_wp_peak_format(uint64_t, uint64_t *);
bool ff_vive_wp_pending(uint64_t, uint64_t *);
bool ff_vive_wp_points_per_value(uint64_t, uint64_t *);
bool ff_vive_wp_position(uint64_t, uint64_t);
bool ff_vive_wp_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_wp_reduce(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wp_release(uint64_t, uint64_t);
bool ff_vive_wp_render(uint64_t, uint64_t *);
bool ff_vive_wp_reserve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wp_set_data(uint64_t, uint64_t);
bool ff_vive_wp_stamp(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wp_width(uint64_t, uint64_t);
bool ff_vive_wp_word(uint64_t, uint64_t);
bool ff_vive_wp_zeros(uint64_t, uint64_t);
#endif
