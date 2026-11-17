/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_aaceq_band(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aaceq_spectral_bits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_aaceq_put(uint64_t, uint64_t, uint64_t);
bool ff_vive_aaceq_assign(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aaceq_wire(uint64_t, uint64_t *);
bool vive_aaceq_sections(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint8_t *, size_t);
