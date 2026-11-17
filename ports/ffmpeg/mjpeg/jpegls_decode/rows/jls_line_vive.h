/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_LINE_H
#define VIVE_JLS_LINE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jls_row_left(uint64_t, uint64_t *);
bool ff_vive_jls_row_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jls_row_regular(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_jls_row_interrupt(uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_decode_line(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t *, uint64_t *);
#endif
#endif
