/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RALF_EXPORTS_H
#define VIVE_RALF_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ralf_build(uint8_t *directory, size_t directory_bytes, uint8_t *cells, size_t cell_bytes,
                     uint8_t *ranks, size_t ranks_bytes, uint8_t *records, size_t records_bytes,
                     uint64_t *used);
bool vive_ralf_open(uint64_t job, const uint8_t *extra, size_t extra_bytes,
                    uint8_t *state, size_t state_bytes, uint64_t invalid, uint64_t unsupported,
                    uint64_t *status);
bool vive_ralf_flush(uint8_t *state, size_t state_bytes);
bool vive_ralf_packet(uint64_t job, const uint8_t *src, size_t extent, uint8_t *fragment, size_t capacity,
                      uint8_t *state, size_t state_bytes, uint8_t *sizes, size_t sizes_bytes,
                      uint64_t size, uint64_t invalid, uint64_t *status, uint64_t *samples);
bool vive_ralf_blocks(uint64_t job, const uint8_t *src, size_t extent, const uint8_t *sizes, size_t sizes_bytes,
                      const uint8_t *directory, size_t directory_bytes, const uint8_t *cells, size_t cells_bytes,
                      uint8_t *coeff, size_t coeff_bytes, uint8_t *left, size_t left_bytes,
                      uint8_t *right, size_t right_bytes, uint8_t *dst0, size_t dst0_bytes,
                      uint8_t *dst1, size_t dst1_bytes, uint64_t start, uint64_t size, uint64_t blocks,
                      uint64_t channels, uint64_t maximum, uint64_t big, uint64_t *samples);
#endif

bool ff_vive_ralf_note(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ralf_rate(uint64_t, uint64_t);
bool ff_vive_ralf_channels(uint64_t, uint64_t);
bool ff_vive_ralf_deliver(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
