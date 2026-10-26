/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_WEBP_H
#define VIVE_WEBP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A nonempty table contains 1..256 RGBA entries and makes src a tightly
 * packed index plane. Without a table, src is tightly packed RGBA8. */
bool vive_webp_plan(const uint8_t *src,size_t length,const uint8_t *palette,size_t palette_size,
                    uint64_t width,uint64_t height,uint64_t *bound,uint64_t *colors,uint64_t *alpha_hint);
bool vive_webp_encode(const uint8_t *src,size_t length,const uint8_t *palette,size_t palette_size,
                      uint8_t *dst,size_t capacity,uint64_t width,uint64_t height,uint64_t *written);

/* Structural RIFF/VP8L inspection. The offset and count identify the complete
 * image payload starting with the VP8L magic. Entropy verification occurs in
 * a decoder; structural inspection alone does not establish decodability. */
bool vive_webp_info(const uint8_t *src,size_t length,uint64_t *width,uint64_t *height,
                    uint64_t *alpha_hint,uint64_t *payload,uint64_t *count);
/* Decode a complete still VP8L image to tightly packed RGBA8. A refusal
 * leaves the destination bytes and written count unchanged. */
bool webp_decode_rgba(const uint8_t *src,size_t length,uint8_t *rgba,size_t capacity,uint64_t *written);
bool webp_decode_argb(const uint8_t *src,size_t length,uint8_t *argb,size_t capacity,uint64_t *written);
#endif
