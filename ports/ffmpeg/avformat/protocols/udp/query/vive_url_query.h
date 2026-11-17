/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_QUERY_H
#define FFMPEG_VIVE_URL_QUERY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_percent_decode(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_query_options(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_query_lookup(uint64_t, const uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vive_query_flag(uint64_t, uint64_t *);
bool ff_vive_query_value(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_query_notice(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
