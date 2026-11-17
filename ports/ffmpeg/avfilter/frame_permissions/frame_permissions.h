/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FRAME_PERMISSIONS_H
#define VIVE_FFMPEG_FRAME_PERMISSIONS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vpr_entropy(uint64_t *);
bool vpr_seed(uint64_t, uint64_t);
bool vpr_trace(uint64_t, uint64_t, uint64_t);
bool vpr_clone(uint64_t, uint64_t *);
bool vpr_writable(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vpr_free(uint64_t);
bool vpr_send(uint64_t, uint64_t, uint64_t *);

bool vive_permissions_init(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_permissions_frame(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *);
#endif
