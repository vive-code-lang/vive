/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_TOKEN_H
#define VIVE_AVUTIL_TOKEN_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_ff_token_delimiters(const uint8_t *terms, size_t size,
                              uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d);
bool vive_ff_av_get_token(const uint8_t *src, size_t len, const uint8_t *terms, size_t n,
                          uint8_t *dst, size_t cap, uint64_t *cursor, uint64_t *length);
bool vive_ff_av_strtok(uint8_t *dst, size_t size, uint64_t a, uint64_t b, uint64_t c,
                       uint64_t d, uint64_t *start, uint64_t *next);
#endif
