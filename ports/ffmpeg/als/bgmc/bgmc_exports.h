/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALS_BGMC_EXPORTS_H
#define VIVE_ALS_BGMC_EXPORTS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool vive_als_bgmc_start(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_als_bgmc_end(uint64_t x0, uint64_t *result);
bool vive_als_bgmc_decode(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result0, uint64_t *result1, uint64_t *result2, uint64_t *result3);
bool vive_als_bgmc_open(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_als_bgmc_close(uint64_t x0);

bool ff_vive_bgmc_alloc(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_bgmc_free(uint64_t, uint64_t);
bool ff_vive_bgmc_log(uint64_t);
bool ff_vive_bgmc_reset(uint64_t);
#endif
