/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MLP_DECODE_H
#define VIVE_FFMPEG_MLP_DECODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mlp_decoder_open(uint64_t job, uint8_t *state, size_t state_size, uint8_t *streams, size_t streams_size,
                           uint64_t downmix, uint64_t requested, uint64_t dsp_modes);
bool vive_mlp_decoder_flush(uint8_t *state, size_t state_size, uint8_t *streams, size_t streams_size);
bool vive_mlp_decoder_receive(uint64_t job, const uint8_t *src, size_t size,
                              uint8_t *state, size_t state_size, uint8_t *streams, size_t streams_size,
                              uint8_t *fields, size_t fields_size, uint8_t *samples, size_t samples_size,
                              uint8_t *lsbs, size_t lsbs_size, uint8_t *noise, size_t noise_size,
                              uint64_t thd, uint64_t downmix, uint64_t downmix_channels, uint64_t invalid,
                              uint64_t *status, uint64_t *got);
bool vive_mlp_pack(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity,
                   const uint8_t *assign, size_t assign_size, const uint8_t *shift, size_t shift_size,
                   uint64_t count, uint64_t channels, uint64_t checksum, uint64_t wide,
                   uint64_t big, uint64_t *next_checksum);
#endif

bool ff_vive_mlp_event(uint64_t job, uint64_t event, uint64_t a, uint64_t b);
bool ff_vive_mlp_format(uint64_t job, uint64_t rate, uint64_t width, uint64_t samples, uint64_t atmos);
bool ff_vive_mlp_layout(uint64_t job, uint64_t mask);
bool ff_vive_mlp_channels(uint64_t job, uint64_t *count);
bool ff_vive_mlp_frame(uint64_t job, const uint8_t *src, size_t size, const uint8_t *assign, size_t assign_size,
                       const uint8_t *shifts, size_t shifts_size, uint64_t count, uint64_t channels,
                       uint64_t seed, uint64_t *status, uint64_t *checksum);
bool ff_vive_mlp_encoding(uint64_t job, uint64_t encoding, uint64_t *status);
bool ff_vive_mlp_clear_downmix(uint64_t job);
bool ff_vive_mlp_key(uint64_t job);
#endif
