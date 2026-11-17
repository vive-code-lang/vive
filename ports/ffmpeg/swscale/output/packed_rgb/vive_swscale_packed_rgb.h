/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_PACKED_RGB_H
#define VIVE_SWSCALE_PACKED_RGB_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_out_rgb_lookup(uint64_t yr, uint64_t ur, uint64_t vr, uint64_t ar,
                             const uint8_t *lw, size_t ln, const uint8_t *cw, size_t cn,
                             const uint8_t *rv, size_t rn, const uint8_t *gu, size_t gn,
                             const uint8_t *gv, size_t vn, const uint8_t *bu, size_t bn,
                             const uint8_t *table, size_t tn, uint8_t *dst, size_t dn,
                             uint64_t width, uint64_t mode, uint64_t yp, uint64_t cp,
                             uint64_t y, uint64_t kind, uint64_t alpha, uint64_t origin,
                             uint64_t wide, uint64_t big);
bool vive_sws_out_rgb_full(uint64_t yr, uint64_t ur, uint64_t vr, uint64_t ar,
                           const uint8_t *lw, size_t ln, const uint8_t *cw, size_t cn,
                           const uint8_t *coeff, size_t ncoeff, uint8_t *dst, size_t dn,
                           uint8_t *er, size_t nr, uint8_t *eg, size_t ng, uint8_t *eb, size_t nb,
                           uint64_t width, uint64_t mode, uint64_t yp, uint64_t cp,
                           uint64_t y, uint64_t kind, uint64_t alpha, uint64_t dither, uint64_t big);
bool vive_sws_out_rgb_eighths(uint64_t yr, uint64_t ur, uint64_t vr, uint64_t ar,
                              const uint8_t *lw, size_t ln, const uint8_t *cw, size_t cn,
                              uint8_t *dst, size_t dn, uint64_t width, uint64_t mode,
                              uint64_t yp, uint64_t cp, uint64_t kind, uint64_t alpha,
                              uint64_t off, uint64_t cy, uint64_t rv, uint64_t bu, uint64_t gu,
                              uint64_t gv, uint64_t rd, uint64_t gd, uint64_t bd);
bool vive_sws_out_rgb_power(uint64_t yr, uint64_t ur, uint64_t vr,
                            const uint8_t *lw, size_t ln, const uint8_t *cw, size_t cn,
                            const uint8_t *coeff, size_t ncoeff, uint8_t *dst, size_t dn,
                            uint64_t width, uint64_t mode, uint64_t yp, uint64_t cp,
                            uint64_t kind, uint64_t full, uint64_t big);
bool ff_vive_sws_output_sample(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
