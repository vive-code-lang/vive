/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MUX_TIMESTAMPS_H
#define VIVE_FFMPEG_MUX_TIMESTAMPS_H
#include <stdbool.h>
#include <stdint.h>
bool ffmts_rescale(uint64_t, uint64_t, uint64_t *);
bool vive_ffmpeg_copy_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_ffmpeg_mux_order(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3, uint64_t *result4);
#endif
