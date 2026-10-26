/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_QTRLE_H
#define VIVE_QTRLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* src, dst, width, height, absolute stride, flipped, paint (0 plan, 1 apply). */
bool vive_qtrle_rgb24_pass(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_qtrle_rgb24(const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
/* Other depths add the coded depth and native word endianness before paint. */
bool vive_qtrle_depth_pass(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_qtrle_depth(const uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
