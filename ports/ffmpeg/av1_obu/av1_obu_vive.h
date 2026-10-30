/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_OBU_VIVE_H
#define VIVE_AV1_OBU_VIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_av1_obu_probe(const uint8_t *, size_t);
bool vive_av1_annexb_probe(const uint8_t *, size_t);
bool vive_av1_config_prefix(uint64_t, uint64_t);
bool vive_av1_obu_header(const uint8_t *, size_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif

#endif

