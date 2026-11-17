/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2018 Chris Johnson. See LICENSE. */
#ifndef VIVE_FFMPEG_DEESSER_H
#define VIVE_FFMPEG_DEESSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vde_power(uint64_t base, uint64_t exponent, uint64_t *bits);
bool vive_deesser_init(uint8_t *state, size_t size, uint64_t channels);
bool vive_deesser_row(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                      uint8_t *state, size_t state_size, uint64_t rate, uint64_t intensity,
                      uint64_t max, uint64_t frequency, uint64_t disabled, uint64_t mode, uint64_t big);
#endif
