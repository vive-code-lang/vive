/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_MATRIX_H
#define VIVE_SWS_MATRIX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_swm_mul(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_swm_invert(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swm_apply(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_swm_basis(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_swm_superset(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
#endif
