/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_FORMAT_H
#define VIVE_PCM_FORMAT_H
#include <stdbool.h>
#include <stdint.h>

bool vive_pcm_packet_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pcm_raw_read(uint64_t io, uint64_t packet, uint64_t align, uint64_t bits, uint64_t rate,
                       uint64_t channels, uint64_t bitrate, uint64_t corrupt, uint64_t *status);
bool vive_pcm_seek_position(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aiff_packet_request(uint64_t left, uint64_t align, uint64_t single, uint64_t *size);
bool vive_aiff_packet_finish(uint64_t request, uint64_t received, uint64_t align, uint64_t block_duration,
                             uint64_t *whole, uint64_t *duration);
#endif
