/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_LLS_H
#define VIVE_FFMPEG_LLS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_lls_setup(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_lls_update(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_lls_predict(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t *);
bool vive_lls_factorize(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
