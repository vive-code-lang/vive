/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_OUTPUT_X86_H
#define VIVE_SWSCALE_OUTPUT_X86_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_sws_output_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sws_x86_fast_plane(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_x86_interleaved(uint64_t, uint64_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_sws_x86_centered_single(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_sws_x86_yuyv(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t,
                       const uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t);
#endif
