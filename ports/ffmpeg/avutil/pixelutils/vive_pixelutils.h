/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_PIXELUTILS_H
#define VIVE_AVUTIL_PIXELUTILS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sad_variant(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define VSAD_WORDS(name) bool vive_sad_##name(const uint8_t *, size_t, const uint8_t *, size_t, \
                                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *)
VSAD_WORDS(two);
VSAD_WORDS(four);
VSAD_WORDS(eight);
VSAD_WORDS(sixteen);
VSAD_WORDS(thirtytwo);
#undef VSAD_WORDS
#endif
