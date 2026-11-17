/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_WEBP_ENTROPY_IMAGE_H
#define VIVE_WEBP_ENTROPY_IMAGE_H
#include <stddef.h>
#include <stdint.h>

/* Decode headerless VP8L entropy to malloc-owned ARGB pixels. Used by the
 * VP8L image and by the separate compressed ALPH plane of a VP8 image. */
int webp_entropy_argb(const uint8_t *data, size_t readable, size_t payload, uint64_t width, uint64_t height,
                      uint8_t **pixels);
#endif
