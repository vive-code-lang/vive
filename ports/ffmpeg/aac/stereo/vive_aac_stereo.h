/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_STEREO_H
#define VIVE_AAC_STEREO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_aac_syntax_bits(uint64_t reader, uint64_t width, uint64_t *value);
bool vive_aac_stereo_read(uint64_t reader, uint64_t groups, uint64_t max_sfb, uint64_t previous,
                          uint8_t *mask, size_t count, uint64_t *mode, uint64_t *bands);

typedef bool ViveAACStereoApply(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                                const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern ViveAACStereoApply vive_aac_stereo_apply, vive_aac_stereo_apply_fixed;
bool ff_aac_stereo_butterfly(uint64_t, uint8_t *, size_t, uint8_t *, size_t);
bool ff_aac_stereo_scaled_copy(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool ff_aac_stereo_overflow(uint64_t);
#endif
