/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SWS_RESIZE_H
#define VIVE_SWS_RESIZE_H

#include "image.h"

enum ViveSwsFilter { VIVE_SWS_POINT, VIVE_SWS_BILINEAR, VIVE_SWS_BICUBIC };

bool vive_sws_resize(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                     uint64_t format, uint64_t filter, uint64_t source_width, uint64_t source_height,
                     uint64_t width, uint64_t height, uint64_t src_stride, uint64_t dst_stride,
                     uint64_t *written);

#endif
