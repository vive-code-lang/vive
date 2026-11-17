/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP2_ENCODER_FILTER_H
#define VIVE_MP2_ENCODER_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mp2_filter_channel(const uint8_t *pcm, size_t pcm_bytes,
                             const uint8_t *window, size_t window_bytes,
                             uint8_t *history, size_t history_bytes,
                             uint8_t *subbands, size_t subband_bytes,
                             uint8_t *scratch, size_t scratch_bytes,
                             uint64_t channels, uint64_t channel,
                             uint64_t offset, uint64_t big, uint64_t *next);
#endif
