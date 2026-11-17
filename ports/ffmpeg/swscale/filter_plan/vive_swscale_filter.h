/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_FILTER_H
#define VIVE_SWSCALE_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swf_shape(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_swf_raw(uint8_t *, size_t, uint8_t *, size_t,
                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_swf_expand(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                     uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_swf_trim(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                   uint64_t, uint64_t *);
bool vive_swf_aligned(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_swf_finish(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
