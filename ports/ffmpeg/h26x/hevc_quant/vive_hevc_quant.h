/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_QUANT_H
#define VIVE_HEVC_QUANT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_quant_plan(uint64_t depth, uint64_t log_size, uint64_t chroma, uint64_t component,
                          uint64_t qp, uint64_t bias, uint64_t pps_offset, uint64_t slice_offset,
                          uint64_t cu_offset, uint64_t enabled, uint64_t skip, uint64_t intra,
                          uint64_t bypass, uint64_t *scale, uint64_t *shift, uint64_t *slot);
bool vive_hevc_quant_scatter(const uint8_t *levels, size_t nlevels, const uint8_t *positions,
                             size_t npositions, const uint8_t *matrix, size_t nmatrix,
                             const uint8_t *dc, size_t ndc, uint8_t *coeffs, size_t ncoeffs,
                             uint64_t log_size, uint64_t scale, uint64_t shift, uint64_t slot,
                             uint64_t big);
#endif
