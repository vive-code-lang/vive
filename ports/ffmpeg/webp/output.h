/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_WEBP_OUTPUT_H
#define VIVE_WEBP_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>


/* A single raw frame for the -lossless 1 mode of FFmpeg's WebP encoders.
 * The independent VP8L encoder owns compression. The public stock profile
 * permits changing hidden RGB under zero alpha and limits axes to 16383. */
bool webp_output_layout(const char *format,uint64_t *layout);
bool vive_webp_frame_size(uint64_t width,uint64_t height,uint64_t layout,uint64_t *bytes);
bool vive_webp_output_plan(uint64_t length,uint64_t width,uint64_t height,uint64_t layout,uint64_t *bound);
bool webp_encode_ffmpeg(const uint8_t *src,size_t length,uint8_t *dst,size_t capacity,uint64_t width,
                        uint64_t height,uint64_t layout,uint64_t *written);
#endif
