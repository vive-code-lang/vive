/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_NAL_HEADERS_H
#define VIVE_NAL_HEADERS_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h26x_header(uint64_t wire, uint64_t format, uint64_t old_kind,
                      uint64_t old_ref, uint64_t old_layer, uint64_t old_time,
                      uint64_t *used, uint64_t *valid, uint64_t *kind,
                      uint64_t *ref, uint64_t *layer, uint64_t *time);
#endif
#endif
