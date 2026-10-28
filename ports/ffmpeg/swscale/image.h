/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SWS_IMAGE_H
#define VIVE_SWS_IMAGE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum ViveSwsFormat {
    VIVE_SWS_MONOW, VIVE_SWS_MONOB, VIVE_SWS_GRAY, VIVE_SWS_GRAY16BE,
    VIVE_SWS_RGB24, VIVE_SWS_RGB48BE, VIVE_SWS_RGBA, VIVE_SWS_YA8, VIVE_SWS_YA16BE
};

bool vive_sws_row_bytes(uint64_t format, uint64_t width, uint64_t *bytes);
/* Success returns the last active destination byte plus one. Stride padding is preserved. */
bool vive_sws_image(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                    uint64_t from, uint64_t to, uint64_t width, uint64_t height,
                    uint64_t src_stride, uint64_t dst_stride, uint64_t *written);
/* Use 1 for scalar horizontal scaling or 4 for the x86 four-sample filter. */
bool vive_sws_image_lanes(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                          uint64_t from, uint64_t to, uint64_t width, uint64_t height,
                          uint64_t src_stride, uint64_t dst_stride, uint64_t lanes, uint64_t *written);

#endif
