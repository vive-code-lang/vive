/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* A native configure measures both. With no target runner, use the
 * observed operand order for the compiler's default loop on this ISA. */
#ifndef VIVE_CELP_CIRC_SCHEDULE
#if ARCH_AARCH64 && defined(__clang__)
#define VIVE_CELP_CIRC_SCHEDULE 1
#elif ARCH_X86_64 && defined(__clang__) && defined(__AVX__) && !defined(__FMA__)
#define VIVE_CELP_CIRC_SCHEDULE 2
#elif (ARCH_X86_64 || (ARCH_PPC64 && defined(__POWER8_VECTOR__))) && defined(__GNUC__) && !defined(__clang__)
#if defined(__AVX__) || ARCH_PPC64
#define VIVE_CELP_CIRC_SCHEDULE 2
#else
#define VIVE_CELP_CIRC_SCHEDULE 3
#endif
#else
#define VIVE_CELP_CIRC_SCHEDULE 0
#endif
#endif

#ifndef VIVE_CELP_FIR_EXPRESSION
#if (ARCH_X86_64 || (ARCH_PPC64 && defined(__POWER8_VECTOR__))) && defined(__GNUC__) && !defined(__clang__)
#define VIVE_CELP_FIR_EXPRESSION 3
#elif ARCH_X86 && defined(__clang__) && defined(__FMA__)
#define VIVE_CELP_FIR_EXPRESSION 2
#else
#define VIVE_CELP_FIR_EXPRESSION 0
#endif
#endif
