/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_OPERAND_PROFILES_H
#define VIVE_CELP_OPERAND_PROFILES_H
#include <stdint.h>

/* Each two-bit rank orders coefficient, history and accumulator when several
 * operands carry NaNs. Pack them in order, grouped by the stages of the
 * four-sample recurrence. Within each pair bit 0 puts history before the
 * coefficient and bit 1 puts the product before the accumulator. The low five
 * bits of the full schedule select arithmetic and NaN rules. */
#define VIVE_CELP_RANKS(setup, short_rows, tap3, even, odd, feedback, tail) \
    ((UINT64_C(setup) << 5) | (UINT64_C(short_rows) << 11) | (UINT64_C(tap3) << 23) | \
     (UINT64_C(even) << 31) | (UINT64_C(odd) << 39) | (UINT64_C(feedback) << 47) | \
     (UINT64_C(tail) << 59))
#define VIVE_CELP_GNU_SSE_RANKS VIVE_CELP_RANKS(0x4, 0x144, 0x0, 0x1, 0x15, 0x100, 0x0)
#define VIVE_CELP_GNU_VECTOR_RANKS VIVE_CELP_RANKS(0x4, 0x555, 0x0, 0x1, 0x15, 0x0, 0x0)
#define VIVE_CELP_CLANG_SSE_RANKS VIVE_CELP_RANKS(0xa, 0x6d8, 0x0, 0x55, 0x55, 0xb99, 0x0)
#define VIVE_CELP_CLANG_AVX_RANKS VIVE_CELP_RANKS(0xa, 0x1, 0x0, 0x0, 0x0, 0xb2c, 0x0)
#define VIVE_CELP_CLANG_FMA_RANKS VIVE_CELP_RANKS(0x2a, 0xebb, 0xaa, 0xaa, 0xaa, 0xaaa, 0x2)

#define VIVE_CELP_SPLIT_NANS(ranks) (UINT64_C(8) | (ranks))
#define VIVE_CELP_FUSED_NANS(ranks) (UINT64_C(16) | (ranks))
#define VIVE_CELP_ORDERED_INPUTS(ranks) (UINT64_C(24) | (ranks))
#endif
