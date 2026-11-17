/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SHORT_PICTURE_PARSER_H
#define VIVE_SHORT_PICTURE_PARSER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_short_picture_end(const uint8_t *input, size_t length, uint64_t state, uint64_t active,
                            uint64_t h263, uint64_t *rolling, uint64_t *found, uint64_t *boundary);
bool vive_short_picture_parse(const uint8_t *input, size_t length, uint64_t call, uint64_t state,
                              uint64_t active, uint64_t h263, uint64_t complete, uint64_t *consumed);
bool ff_vive_short_parser_save(uint64_t call, uint64_t state, uint64_t found);
bool ff_vive_short_parser_combine(uint64_t call, uint64_t next, uint64_t *status, uint64_t *length);
bool ff_vive_short_parser_publish(uint64_t call, uint64_t present);
#endif
