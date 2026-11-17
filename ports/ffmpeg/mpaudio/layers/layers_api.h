/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_LAYERS_API_H
#define VIVE_MPA_LAYERS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mpa_layer_factors(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mpa_layer_plan(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mpa_layer_samples(const uint8_t *, size_t, uint8_t *, size_t,
                            const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
