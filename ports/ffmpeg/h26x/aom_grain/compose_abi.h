/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AOM_COMPOSE_ABI_H
#define VIVE_AOM_COMPOSE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aom_grain_compose(uint8_t *yfield, size_t ny, uint8_t *ufield, size_t nu,
                           uint8_t *vfield, size_t nv, uint8_t *yscale, size_t sy,
                           uint8_t *uscale, size_t su, uint8_t *vscale, size_t sv,
                           const uint8_t *yc, size_t ncy, const uint8_t *uc, size_t ncu,
                           const uint8_t *vc, size_t ncv, const uint8_t *yp, size_t npy,
                           const uint8_t *up, size_t npu, const uint8_t *vp, size_t npv,
                           uint64_t job, uint64_t height, uint64_t y, uint64_t u, uint64_t v,
                           uint64_t from_luma, uint64_t subx, uint64_t suby, uint64_t depth,
                           uint64_t big, uint64_t seed, uint64_t grain_shift,
                           uint64_t lag, uint64_t ar_shift);
bool ff_vive_aom_compose_row(uint64_t job, uint64_t row);
#endif
