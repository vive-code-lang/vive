/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JPEGLS_LSE_H
#define VIVE_JPEGLS_LSE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jls_lse_preset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jls_lse_palette_note(uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t);
bool ff_vive_jls_lse_message(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_lse_marker(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif

#endif
