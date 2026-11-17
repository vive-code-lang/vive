/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_STRING_STORAGE_H
#define VIVE_STRING_STORAGE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static inline bool ff_vive_string_tail_octet(uint64_t tail, uint64_t at, uint64_t *out)
{
    *out = ((const uint8_t *)(uintptr_t)tail)[at];
    return true;
}
bool ff_vive_string_vsnprintf(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_string_allocate(uint64_t, uint64_t);
bool ff_vive_string_release(uint64_t);
bool ff_vive_string_append(uint64_t, const uint8_t *, size_t);

bool vive_ff_av_strlcopy(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_path_part(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_path_capacity(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_path_join(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_ff_av_format_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_av_format_new(uint64_t);
bool vive_ff_av_replace(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        const uint8_t *, size_t);
#endif
