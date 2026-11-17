/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TEMPO_H
#define VIVE_FFMPEG_TEMPO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_tempo_config(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tempo_release(uint64_t);
bool vive_tempo_origin(uint8_t *, size_t);
bool vive_tempo_frame(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tempo_request(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vive_tempo_hann(uint8_t *, size_t, uint64_t);
bool vive_tempo_downmix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tempo_product(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_tempo_peak(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_tempo_blend(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool vtp_allocate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vtp_release(uint64_t, uint64_t);
bool vtp_open_plan(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vtp_close_plan(uint64_t, uint64_t);
bool vtp_hann(uint64_t);
bool vtp_release_output(uint64_t);
bool vtp_new_output(uint64_t, uint64_t, uint64_t);
bool vtp_drop_input(uint64_t);
bool vtp_first_pts(uint64_t, uint64_t *);
bool vtp_rescale_samples(uint64_t, uint64_t, uint64_t *);
bool vtp_send(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vtp_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vtp_zero(uint64_t, uint64_t, uint64_t, uint64_t);
bool vtp_downmix(uint64_t, uint64_t, uint64_t);
bool vtp_forward_fft(uint64_t, uint64_t);
bool vtp_product(uint64_t, uint64_t, uint64_t);
bool vtp_inverse_fft(uint64_t);
bool vtp_peak(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vtp_blend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
