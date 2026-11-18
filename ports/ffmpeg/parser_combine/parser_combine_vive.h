/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PARSER_COMBINE_H
#define VIVE_PARSER_COMBINE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_parser_carry(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_parser_append(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_parser_restore(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_parser_reserve(uint64_t, uint64_t);
bool ff_vive_parser_append(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_parser_tail(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

#endif
