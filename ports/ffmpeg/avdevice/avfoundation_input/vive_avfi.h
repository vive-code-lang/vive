/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFI_H
#define VIVE_AVFI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_avfi_attach(uint64_t, uint64_t, uint64_t *);
bool ff_avfi_configure(uint64_t, uint64_t, uint64_t *);
bool ff_avfi_count(uint64_t, uint64_t, uint64_t *);
bool ff_avfi_default(uint64_t, uint64_t, uint64_t *);
bool ff_avfi_matches(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_avfi_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_avfi_retain(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_avfi_session(uint64_t, uint64_t *);
bool ff_avfi_show(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_avfi_start(uint64_t);
bool vive_avfi_header(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result);
bool vive_avfi_url(const uint8_t *p0, size_t n0, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
#endif
