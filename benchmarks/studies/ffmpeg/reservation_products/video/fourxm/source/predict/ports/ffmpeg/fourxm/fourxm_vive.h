/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef AVCODEC_FOURXM_VIVE_H
#define AVCODEC_FOURXM_VIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_fourxm_predict(const uint8_t *src, size_t src_size,
                         uint8_t *dst, size_t dst_size,
                         uint64_t source, uint64_t target, uint64_t motion,
                         uint64_t logw, uint64_t rows, uint64_t stride,
                         uint64_t scale, uint64_t dc, uint64_t big);
#endif

#endif
