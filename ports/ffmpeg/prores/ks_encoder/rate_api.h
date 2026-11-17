/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_RATE_API_H
#define VIVE_PRORES_KS_RATE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prores_ks_rate_row(uint64_t, uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t);
bool ff_vive_ks_rate_gather(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ks_rate_alpha(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_rate_matrix(uint64_t, uint64_t);
bool ff_vive_ks_rate_color(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
