/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVSTRINGS_H
#define VIVE_AVSTRINGS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_av_prefix(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ff_av_search(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ff_av_compare(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ff_av_match_name(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_ff_av_match_list(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ff_utf8_scalar(const uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
