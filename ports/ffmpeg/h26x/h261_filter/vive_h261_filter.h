/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H261_FILTER_H
#define VIVE_H261_FILTER_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool vive_h261_filter_macroblock(uint8_t *y, size_t yn, uint8_t *cb, size_t cn, uint8_t *cr, size_t rn,
                                 uint8_t *scratch, size_t scratchn, uint64_t y0, uint64_t dy,
                                 uint64_t c0, uint64_t dc);
#endif
