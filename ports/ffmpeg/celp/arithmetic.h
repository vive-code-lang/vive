/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_ARITHMETIC_H
#define VIVE_CELP_ARITHMETIC_H
#include "config.h"
#include "ffbuild/celp_schedule.h"
#include "operand_profiles.h"

/* A native build or a cross build with --target-exec measures these in
 * configure. Otherwise use the default schedule for the cross compiler. */
#ifndef VIVE_CELP_BLOCK_SCHEDULE
#if ARCH_X86_64 && defined(__clang__) && defined(__FMA__)
#define VIVE_CELP_BLOCK_SCHEDULE (2 | VIVE_CELP_FUSED_NANS(VIVE_CELP_CLANG_FMA_RANKS))
#elif ARCH_X86_64 && defined(__clang__) && defined(__AVX__)
#define VIVE_CELP_BLOCK_SCHEDULE (3 | VIVE_CELP_SPLIT_NANS(VIVE_CELP_CLANG_AVX_RANKS))
#elif ARCH_X86_64 && defined(__clang__)
#define VIVE_CELP_BLOCK_SCHEDULE (1 | VIVE_CELP_SPLIT_NANS(VIVE_CELP_CLANG_SSE_RANKS))
#elif ARCH_X86_32 && defined(__clang__) && defined(__FMA__)
#define VIVE_CELP_BLOCK_SCHEDULE 2
#elif ARCH_X86_32 && defined(__clang__)
#define VIVE_CELP_BLOCK_SCHEDULE 1
#elif ARCH_X86_64 && defined(__GNUC__) && defined(__AVX__)
#define VIVE_CELP_BLOCK_SCHEDULE (4 | VIVE_CELP_SPLIT_NANS(VIVE_CELP_GNU_VECTOR_RANKS))
#elif ARCH_X86_64 && defined(__GNUC__)
#define VIVE_CELP_BLOCK_SCHEDULE (4 | VIVE_CELP_SPLIT_NANS(VIVE_CELP_GNU_SSE_RANKS))
#elif ARCH_PPC64 && defined(__POWER8_VECTOR__) && defined(__GNUC__) && !defined(__clang__)
#define VIVE_CELP_BLOCK_SCHEDULE (4 | VIVE_CELP_SPLIT_NANS(VIVE_CELP_GNU_VECTOR_RANKS))
#elif ARCH_ARM && defined(__ARM_FP) && defined(__GNUC__) && !defined(__clang__)
#define VIVE_CELP_BLOCK_SCHEDULE (4 | VIVE_CELP_ORDERED_INPUTS(VIVE_CELP_GNU_VECTOR_RANKS))
#elif ARCH_MIPS && !ARCH_MIPS64 && defined(__clang__) && __mips_isa_rev == 2
#define VIVE_CELP_BLOCK_SCHEDULE 3
#elif defined(__GNUC__) && !defined(__clang__)
#define VIVE_CELP_BLOCK_SCHEDULE 4
#else
#define VIVE_CELP_BLOCK_SCHEDULE 0
#endif
#endif
#ifndef VIVE_CELP_TAIL_GROUP
#if ARCH_AARCH64 && defined(__clang__)
#define VIVE_CELP_TAIL_GROUP 4
#define VIVE_CELP_NEGATIVE_TAIL_PRODUCT 1
#else
#define VIVE_CELP_TAIL_GROUP 0
#define VIVE_CELP_NEGATIVE_TAIL_PRODUCT 0
#endif
#endif
#ifndef VIVE_CELP_FIR_SPLIT_GROUP
#if ARCH_AARCH64 && defined(__clang__)
#define VIVE_CELP_FIR_SPLIT_GROUP 4
#else
#define VIVE_CELP_FIR_SPLIT_GROUP 0
#endif
#endif
#include "fir_defaults.h"
#endif
