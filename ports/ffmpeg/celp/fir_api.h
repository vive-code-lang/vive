/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_FIR_API_H
#define VIVE_CELP_FIR_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VIVE_CELP_FIR_INPUTS const uint8_t *, size_t, const uint8_t *, size_t, \
                             const uint8_t *, size_t, const uint8_t *, size_t, \
                             uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t
bool vive_celp_circ_add(VIVE_CELP_FIR_INPUTS, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_celp_fir(VIVE_CELP_FIR_INPUTS, uint64_t, uint64_t, uint64_t);
#undef VIVE_CELP_FIR_INPUTS
#endif
