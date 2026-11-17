/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_QUANT_METRICS_H
#define VIVE_AAC_QUANT_METRICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_qmetric_pow34(uint64_t value, uint64_t *bits);
bool vive_aac_qmetric_quant(uint64_t coef, uint64_t q, uint64_t rounding, uint64_t *index);
bool vive_aac_qmetric_book(uint64_t peak, uint64_t sf, const uint8_t *powers, size_t power_bytes,
                           const uint8_t *books, size_t book_bytes, uint64_t big, uint64_t *book);
bool vive_aac_qmetric_peak(const uint8_t *scaled, size_t bytes, uint64_t group, uint64_t width,
                           uint64_t big, uint64_t *bits);
bool vive_aac_qmetric_form(const uint8_t *scaled, size_t bytes, uint64_t group, uint64_t width,
                           uint64_t threshold, uint64_t slope, uint64_t big, uint64_t *bits);
bool vive_aac_qmetric_minsf(uint64_t coef, uint64_t *scale);
bool vive_aac_qmetric_maxsf(uint64_t coef, uint64_t *scale);
bool vive_aac_qmetric_nearest(uint64_t value, const uint8_t *array, size_t bytes,
                              uint64_t big, uint64_t *index);
bool vive_aac_qmetric_bmax(uint64_t b, uint64_t *bits);
bool vive_aac_qmetric_lcg(uint64_t seed, uint64_t *next);
#endif
