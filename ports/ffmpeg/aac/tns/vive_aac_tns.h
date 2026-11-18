/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_TNS_H
#define VIVE_AAC_TNS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_tns_read(const uint8_t *src, size_t bytes, uint64_t start, uint64_t cap,
                       uint64_t windows, uint64_t short_window, uint64_t usac, uint64_t main_profile,
                       uint64_t fixed, uint64_t big_endian, uint8_t *counts, size_t count_bytes,
                       uint8_t *lengths, size_t length_bytes, uint8_t *orders, size_t order_bytes,
                       uint8_t *directions, size_t direction_bytes, uint8_t *coeffs, size_t coef_bytes,
                       const uint8_t *map0, size_t n0, const uint8_t *map1, size_t n1,
                       const uint8_t *map2, size_t n2, const uint8_t *map3, size_t n3,
                       uint64_t *cursor, uint64_t *invalid_order, uint64_t *max_order);
typedef bool ViveAACTnsFilter(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern ViveAACTnsFilter vive_aac_tns_filter, vive_aac_tns_filter_fixed;
#endif
