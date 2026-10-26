/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_TRANSPOSE_API_H
#define VIVE_TRANSPOSE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* width/height are input plane dimensions. The destination view spans only the
   output rows [first,end). Views begin at their lowest addresses; pitches are
   positive magnitudes, with negative original line direction indicated separately. */
bool vive_transpose_slice(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                          uint64_t width, uint64_t height, uint64_t first, uint64_t end,
                          uint64_t unit, uint64_t src_pitch, uint64_t dst_pitch,
                          uint64_t src_negative, uint64_t dst_negative, uint64_t dir,
                          uint64_t *written);
#endif
