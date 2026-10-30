/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AMR_PARSER_H
#define VIVE_AMR_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_amr_frame_plan(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *);
bool vive_amr_running_rate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif

#endif
