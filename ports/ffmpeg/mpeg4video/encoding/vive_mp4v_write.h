/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MP4V_WRITE_H
#define VIVE_FFMPEG_MP4V_WRITE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mp4v_encoder_clock(uint64_t time, uint64_t denominator, uint64_t *base);
bool vive_mp4v_fill_dc(const uint8_t *book, size_t book_bytes, uint8_t *bits, size_t bits_bytes,
                       uint8_t *lengths, size_t length_bytes, uint64_t big);
bool vive_mp4v_fill_rl(const uint8_t *vlc, size_t vlc_bytes, const uint8_t *runs, size_t run_bytes,
                       const uint8_t *levels, size_t level_bytes, uint8_t *bits, size_t bits_bytes,
                       uint8_t *lengths, size_t length_bytes, uint8_t *max_run, size_t max_bytes,
                       uint64_t count, uint64_t first_last, uint64_t big);
bool vive_mp4v_fill_motion_codes(uint8_t *fcodes, size_t bytes, uint64_t limit, uint64_t max_fcode);
#endif
