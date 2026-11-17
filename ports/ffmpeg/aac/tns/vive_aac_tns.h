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
bool vive_aac_tns_plan(const uint8_t *counts, size_t count_bytes, const uint8_t *lengths, size_t length_bytes,
                       const uint8_t *orders, size_t order_bytes, const uint8_t *directions, size_t dir_bytes,
                       const uint8_t *offsets, size_t offset_bytes, uint64_t windows, uint64_t num_bands,
                       uint64_t max_tns_band, uint64_t max_sfb, uint64_t big_endian,
                       uint8_t *plan, size_t plan_bytes, uint64_t *filters);
typedef bool vive_aac_tns_kernel_fn(const uint8_t *spectrum, size_t bytes, uint8_t *staging, size_t stage_bytes,
                                    const uint8_t *reflections, size_t refl_bytes, const uint8_t *band, size_t band_bytes,
                                    uint8_t *lpc, size_t lpc_bytes, uint64_t decode, uint64_t fused,
                                    uint64_t big_endian, uint64_t *written);
extern vive_aac_tns_kernel_fn vive_aac_tns_kernel, vive_aac_tns_kernel_fixed;
bool vive_aac_tns_publish(const uint8_t *plan, size_t plan_bytes, uint64_t filters,
                          const uint8_t *staging, size_t bytes, uint8_t *spectrum, size_t spectrum_bytes,
                          uint64_t *copied);
#endif
