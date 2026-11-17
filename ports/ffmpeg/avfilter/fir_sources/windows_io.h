/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIR_WINDOW_MATH_H
#define VIVE_FIR_WINDOW_MATH_H
#include <stdbool.h>
#include <stdint.h>

bool vfir_sin32(uint64_t, uint64_t *);
bool vfir_cos32(uint64_t, uint64_t *);
bool vfir_sin64(uint64_t, uint64_t *);
bool vfir_cos64(uint64_t, uint64_t *);
bool vfir_exp64(uint64_t, uint64_t *);
bool vfir_cosh64(uint64_t, uint64_t *);
bool vfir_sqrt64(uint64_t, uint64_t *);
bool vfir_pow32(uint64_t, uint64_t, uint64_t *);
#endif
