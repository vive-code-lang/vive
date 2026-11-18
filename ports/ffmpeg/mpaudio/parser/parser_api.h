/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_PARSER_API_H
#define VIVE_MPA_PARSER_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mpa_parse_scan(uint64_t writer, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mpa_parse_keep(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mpa_parse_ahx(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
