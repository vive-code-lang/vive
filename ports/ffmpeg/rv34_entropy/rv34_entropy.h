/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_ENTROPY_H
#define VIVE_RV34_ENTROPY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_coded_pattern(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                             const uint8_t *, size_t, uint64_t first, uint64_t big, uint64_t *);
bool vive_rv34_coefficients(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t first, uint64_t second, uint64_t third,
                            uint64_t coeff, uint64_t dc, uint64_t ac1, uint64_t ac2, uint64_t big,
                            uint64_t *);
bool vive_rv34_vlc_book(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint8_t *, size_t, uint8_t *, size_t, uint64_t start, uint64_t big,
                        uint64_t *root, uint64_t *finish);
bool vive_rv34_vlc_set(uint64_t quant, uint64_t modifier, uint64_t inter, uint64_t *book);
#endif
#endif
