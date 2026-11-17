/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_RKA_DECODER_H
#define VIVE_FFMPEG_RKA_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_rka_range_start(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_rka_channel(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_rka_header(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_rka_reset_channel(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_rka_emit(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_rka_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rka_channel_start(uint64_t, uint64_t);
bool ff_vive_rka_channel_run(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rka_frame_acquire(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rka_frame_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
