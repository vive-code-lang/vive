/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_INTRA_MODES_H
#define VIVE_FFMPEG_AVC_INTRA_MODES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_intra4_modes(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_intra_mode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
