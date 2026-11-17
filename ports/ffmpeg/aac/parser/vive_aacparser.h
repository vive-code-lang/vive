/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PARSER_H
#define VIVE_AAC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aacp_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aacp_progress(uint64_t, uint64_t, uint64_t);
bool ff_vive_aacp_key(uint64_t, uint64_t);
bool ff_vive_aacp_header(uint64_t, uint64_t *);
bool ff_vive_aacp_statistics(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
