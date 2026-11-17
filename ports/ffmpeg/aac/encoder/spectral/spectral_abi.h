/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aacs_cbrt(uint64_t, uint64_t *);
bool ff_vive_aacs_put(uint64_t, uint64_t, uint64_t);
bool vive_aacs_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aacs_zero(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aacs_spectral(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
