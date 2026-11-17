/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_PARSER_H
#define VIVE_RV34_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_picture(const uint8_t *, size_t, uint64_t rv30, uint64_t key_dts, uint64_t key_pts,
                       uint64_t pts, uint64_t kind, uint64_t *dts, uint64_t *stamp,
                       uint64_t *time, uint64_t *picture_type);
#endif
#endif
