/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_ID_H
#define VIVE_PCM_ID_H
#include <stdbool.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_format_pcm_slot(uint64_t depth, uint64_t floating, uint64_t big, uint64_t signs, uint64_t *slot);
#endif
#endif
