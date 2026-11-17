/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SPDIF_MAT_H
#define VIVE_SPDIF_MAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define MAT_FRAME_SIZE 61424

bool vive_spdif_mat_packet(uint64_t job, const uint8_t *packet, size_t length,
                           uint8_t *first, size_t first_size, uint8_t *second, size_t second_size,
                           uint64_t invalid, uint64_t bug, uint64_t *status);
bool ff_vive_mat_major(uint64_t, uint64_t);
bool ff_vive_mat_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mat_timing(uint64_t, uint64_t, uint64_t);
bool ff_vive_mat_unusual(uint64_t, uint64_t);
bool ff_vive_mat_position(uint64_t, uint64_t *);
bool ff_vive_mat_rollover(uint64_t, uint64_t);
bool ff_vive_mat_inserted(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mat_waiting(uint64_t);
bool ff_vive_mat_burst(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
