/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_REORDER_H
#define VIVE_VP9_REORDER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp9_reorder_before(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_reorder_decode_first(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vp9_reorder_drain(uint64_t, uint64_t, uint64_t);
bool vive_vp9_reorder_show(uint8_t *, size_t, uint64_t, uint64_t);
#endif
#endif
