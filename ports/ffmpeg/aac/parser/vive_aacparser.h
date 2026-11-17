/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PARSER_H
#define VIVE_AAC_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_aacp_plan(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aacp_wait(uint64_t, uint64_t, uint64_t *);
bool vive_aacp_info(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
