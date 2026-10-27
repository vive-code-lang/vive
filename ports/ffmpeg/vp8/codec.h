/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_VP8_H
#define VIVE_VP8_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Raw packet header. Interframe dimensions come from the most recent keyframe. */
bool vive_vp8_header(const uint8_t *src,size_t size,uint64_t *key,uint64_t *version,uint64_t *show,
                     uint64_t *width,uint64_t *height,uint64_t *control_offset,uint64_t *control_size);
/* Offsets/sizes within one static lossy WebP RIFF file. */
bool vive_vp8_webp_packet(const uint8_t *src,size_t size,uint64_t *offset,uint64_t *count,
                          uint64_t *alpha_offset,uint64_t *alpha_count);
/* Tight Y, U, V and optional A planes. The destination and count retain their
 * original contents when codec data, capacity, or aliasing requires refusal. */
bool vp8_decode_key(const uint8_t *src,size_t size,uint8_t *dst,size_t capacity,uint64_t *written);
bool vp8_decode_webp(const uint8_t *src,size_t size,uint8_t *dst,size_t capacity,uint64_t *written);
bool vp8_ivf_output(const uint8_t *src, size_t size, bool info, uint8_t **out, uint64_t *written);
#endif
