/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TPEL_H
#define VIVE_TPEL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_tpel_predict(const uint8_t *source, size_t, uint8_t *destination, size_t,
                       uint64_t first_source, uint64_t first_dest, uint64_t stride,
                       uint64_t width, uint64_t height, uint64_t dx, uint64_t dy, uint64_t average);
#endif
#endif
