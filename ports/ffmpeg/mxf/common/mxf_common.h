/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_COMMON_H
#define VIVE_MXF_COMMON_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_pixel_layout(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t stride,uint64_t offset,uint64_t *found,uint64_t *slot);
bool vive_mxf_content_rate(uint64_t numerator,uint64_t denominator,uint64_t *rate);
#endif
#endif
