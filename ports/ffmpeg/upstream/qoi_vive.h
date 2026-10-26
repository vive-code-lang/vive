/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_QOI_H
#define VIVE_FFMPEG_QOI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_qoi_header(const uint8_t *, size_t, uint64_t *);
bool vive_qoi_info(const uint8_t *, size_t, uint64_t *);
bool vive_qoi_decode_frame(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t stride, uint64_t components, uint64_t reverse, uint64_t *);
bool vive_qoi_encode_frame(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t width, uint64_t height, uint64_t stride,
                           uint64_t components, uint64_t reverse, uint64_t colorspace, uint64_t *);
#endif
