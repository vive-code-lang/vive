/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_RN_PITCH_H
#define VIVE_FFMPEG_RN_PITCH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
enum { RN_PITCH_WORK_FLOATS = 1590 };
bool vive_rn_pitch(const uint8_t *input, size_t input_bytes, uint8_t *history, size_t history_bytes,
                   uint8_t *scratch, size_t scratch_bytes, uint64_t previous_period,
                   uint64_t previous_gain_bits, uint64_t big_endian, uint64_t *period, uint64_t *gain_bits);
#endif
