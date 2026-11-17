/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_RC4_H
#define VIVE_AVUTIL_RC4_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av_rc4_key(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_av_rc4_stream(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
