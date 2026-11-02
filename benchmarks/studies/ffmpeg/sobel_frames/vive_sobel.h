/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SOBEL_H
#define VIVE_SOBEL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveSobelRow(const uint8_t *top, size_t ntop, const uint8_t *mid, size_t nmid,
                          const uint8_t *bot, size_t nbot, uint8_t *dst, size_t ndst,
                          uint64_t left, uint64_t center, uint64_t right, uint64_t step,
                          uint64_t big, uint64_t scale, uint64_t bias, uint64_t peak, uint64_t fused);
ViveSobelRow vive_sobel_row;
typedef bool ViveSobelByteRow(const uint8_t *top, size_t ntop, const uint8_t *mid, size_t nmid,
                             const uint8_t *bot, size_t nbot, uint8_t *dst, size_t ndst,
                             uint64_t left, uint64_t center, uint64_t right, uint64_t scale, uint64_t bias);
typedef bool ViveSobelHalfRow(const uint8_t *top, size_t ntop, const uint8_t *mid, size_t nmid,
                             const uint8_t *bot, size_t nbot, uint8_t *dst, size_t ndst,
                             uint64_t left, uint64_t center, uint64_t right, uint64_t scale, uint64_t bias, uint64_t peak);
ViveSobelByteRow vive_sobel_byte, vive_sobel_icl;
ViveSobelHalfRow vive_sobel_half_le, vive_sobel_half_be;
#if defined(VIVE_SOBEL_FMA_ROW)
ViveSobelByteRow vive_sobel_icl_fma;
#endif
#endif
